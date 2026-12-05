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

public import Papers.arxiv_1605_00724.SystemModel
import Mathlib.Analysis.Complex.Arg

/-!
# Codebook-Search / Noncoherent Detection Duality and 3D Channel Decomposition

Formalizes the Generalized Likelihood Ratio Test (GLRT) equivalence between beamforming codebook
search and Noncoherent Sequence Detection (NCSD), the vertical/horizontal decomposition of 3D
UPA channel vectors, and the exact separability of Kronecker Product Codebook (KPC) search on
fully spatially correlated channels.

## Main declarations

* `Papers.arxiv_1605_00724.hermInner`: Hermitian inner product $\mathbf{y}^H \mathbf{x}$.
* `Papers.arxiv_1605_00724.glrtNormSq_eq`: Expansion of
  $\|\mathbf{y} - \alpha e^{j\theta}\hat{\mathbf{x}}\|_2^2$.
* `Papers.arxiv_1605_00724.sInf_glrtNormSq_phase`: Phase minimization over $\theta \in [0, 2\pi)$.
* `Papers.arxiv_1605_00724.glrtMetric`, `Papers.arxiv_1605_00724.glrtMetric_eq`:
  GLRT NCSD metric $\inf_{\beta \in \mathbb{C}} \|\mathbf{y} - \beta \hat{\mathbf{x}}\|_2^2
  = \|\mathbf{y}\|_2^2 - |\mathbf{y}^H \hat{\mathbf{x}}|^2 / \|\hat{\mathbf{x}}\|_2^2$.
* `Papers.arxiv_1605_00724.beamforming_duality_iff`: Equivalence between maximizing beamforming
  SNR gain and minimizing the GLRT NCSD metric over any nonzero codebook.
* `Papers.arxiv_1605_00724.decompV`, `Papers.arxiv_1605_00724.decompH`:
  Vertical and horizontal channel vector decompositions $\hat{\mathbf{H}}_V, \hat{\mathbf{H}}_H$.
* `Papers.arxiv_1605_00724.fullCorr_joint_optimality_of_subproblems`:
  Exact decoupling of KPC search into independent vertical and horizontal subproblems under
  full spatial correlation.

## Source correspondence

* `globecom.tex` (`arXiv:1605.00724v1`): Section IV-A (Eqs. (6)–(9)) and
  Section IV-B Step 1 (Eqs. (10)–(13)).

## Formalization notes

* Eq. (9) and Eqs. (12)–(13) write the transpose $\mathbf{H}^T$ (and $\hat{\mathbf{H}}_H^T$,
  $\hat{\mathbf{H}}_V^T$) in the GLRT residual, whereas matching Eq. (8)'s Hermitian inner product
  $|\mathbf{y}^H \mathbf{v}|^2$ to Eq. (6)'s $|\mathbf{H}\mathbf{v}|^2$ requires the conjugate
  transpose $\mathbf{y} = \mathbf{H}^H$ (`fun i ↦ star (H i)`); see `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00724

open Complex Real

/-- Hermitian inner product $\mathbf{y}^H \mathbf{x} = \sum_i \overline{y_i} x_i$. -/
noncomputable def hermInner {ι : Type*} [Fintype ι] (y x : ι → ℂ) : ℂ :=
  ∑ i : ι, star (y i) * x i

lemma hermInner_def {ι : Type*} [Fintype ι] (y x : ι → ℂ) :
    hermInner y x = ∑ i : ι, star (y i) * x i :=
  rfl

/-- Relating `hermInner` with the row-column pairing `channelPair`:
`hermInner (star ∘ H) v = channelPair H v`. -/
lemma hermInner_star_eq_channelPair {ι : Type*} [Fintype ι] (H v : ι → ℂ) :
    hermInner (fun i ↦ star (H i)) v = channelPair H v := by
  simp [hermInner_def, channelPair_def]

/-- Expansion of the squared residual norm for noncoherent GLRT detection:
$\|\mathbf{y} - \alpha e^{j\theta}\hat{\mathbf{x}}\|_2^2
= \|\mathbf{y}\|_2^2 + \alpha^2 \|\hat{\mathbf{x}}\|_2^2
- 2\alpha \mathrm{Re}(e^{j\theta}\mathbf{y}^H\hat{\mathbf{x}})$. -/
theorem glrtNormSq_eq {ι : Type*} [Fintype ι] (y x : ι → ℂ) (α θ : ℝ) :
    vecNormSq (y - ((α : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • x) =
      vecNormSq y + α ^ 2 * vecNormSq x -
        2 * α * (Complex.exp (Complex.I * (θ : ℂ)) * hermInner y x).re := by
  have hcoord : ∀ i : ι,
      ‖y i - (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * x i‖ ^ 2 =
        ‖y i‖ ^ 2 + α ^ 2 * ‖x i‖ ^ 2 -
          2 * α * (Complex.exp (Complex.I * (θ : ℂ)) * (star (y i) * x i)).re := by
    intro i
    set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have he_mul : e * star e = 1 := by
      have hst : star e = Complex.exp (-Complex.I * (θ : ℂ)) := by
        simp [e, ← Complex.exp_conj, mul_comm]
      rw [hst, ← Complex.exp_add]
      have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq, hnorm_sq (y i), hnorm_sq (x i)]
    have hstar_term : star (y i - (α : ℂ) * e * x i) =
        star (y i) - (α : ℂ) * star e * star (x i) := by
      simp [mul_assoc]
    rw [hstar_term]
    have hexpand :
        (y i - (α : ℂ) * e * x i) * (star (y i) - (α : ℂ) * star e * star (x i)) =
          y i * star (y i) + (((α ^ 2 : ℝ) : ℂ) * (e * star e)) * (x i * star (x i)) -
            (α : ℂ) * (e * (star (y i) * x i) + star (e * (star (y i) * x i))) := by
      simp only [star_mul, star_star, Complex.ofReal_pow]
      ring
    rw [hexpand, he_mul, mul_one]
    have hconj_sum :
        (e * (star (y i) * x i) + star (e * (star (y i) * x i))).re =
          2 * (e * (star (y i) * x i)).re := by
      rw [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hconj_sum]
    ring
  simp only [vecNormSq_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcoord,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hermInner_def, Finset.mul_sum, Complex.re_sum]

lemma exists_phase_align (z : ℂ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (Complex.exp (Complex.I * (θ : ℂ)) * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · refine ⟨0, ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩, ?_⟩
    simp [hz]
  · have hpi := Real.pi_pos
    have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
    by_cases hneg : 0 ≤ -z.arg
    · refine ⟨-z.arg, ⟨hneg, by linarith⟩, ?_⟩
      have hdecomp := Complex.norm_mul_exp_arg_mul_I z
      calc
        (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z).re
            = (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) *
                ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I))).re := by
              conv_lhs => arg 1; arg 2; rw [← hdecomp]
        _ = ((‖z‖ : ℂ) * (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) *
              Complex.exp ((z.arg : ℂ) * Complex.I))).re := by ring_nf
        _ = ((‖z‖ : ℂ) * Complex.exp 0).re := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
        _ = ‖z‖ := by simp
    · push Not at hneg
      refine ⟨2 * Real.pi - z.arg, ⟨by linarith, by linarith⟩, ?_⟩
      have hdecomp := Complex.norm_mul_exp_arg_mul_I z
      have hexp_per : Complex.exp (Complex.I * ((2 * Real.pi - z.arg : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) := by
        have hsplit : Complex.I * ((2 * Real.pi - z.arg : ℝ) : ℂ) =
            Complex.I * ((-z.arg : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      calc
        (Complex.exp (Complex.I * ((2 * Real.pi - z.arg : ℝ) : ℂ)) * z).re
            = (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) *
                ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I))).re := by
              rw [hexp_per]
              conv_lhs => arg 1; arg 2; rw [← hdecomp]
        _ = ((‖z‖ : ℂ) * (Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) *
              Complex.exp ((z.arg : ℂ) * Complex.I))).re := by ring_nf
        _ = ((‖z‖ : ℂ) * Complex.exp 0).re := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
        _ = ‖z‖ := by simp

/-- Phase minimization in GLRT noncoherent sequence detection: for $\alpha \ge 0$,
$\inf_{\theta \in [0, 2\pi)} \|\mathbf{y} - \alpha e^{j\theta}\hat{\mathbf{x}}\|_2^2
= \|\mathbf{y}\|_2^2 + \alpha^2 \|\hat{\mathbf{x}}\|_2^2
- 2\alpha |\mathbf{y}^H\hat{\mathbf{x}}|$. -/
theorem sInf_glrtNormSq_phase {ι : Type*} [Fintype ι] (y x : ι → ℂ) {α : ℝ} (hα : 0 ≤ α) :
    sInf { vecNormSq (y - ((α : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • x) |
      θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) } =
      vecNormSq y + α ^ 2 * vecNormSq x - 2 * α * ‖hermInner y x‖ := by
  apply le_antisymm
  · obtain ⟨θ₀, hθ₀, halign⟩ := exists_phase_align (hermInner y x)
    refine csInf_le ⟨0, ?_⟩ ⟨θ₀, hθ₀, ?_⟩
    · rintro _ ⟨θ, _, rfl⟩
      exact vecNormSq_nonneg _
    · rw [glrtNormSq_eq, halign]
  · refine le_csInf ?_ ?_
    · exact ⟨_, ⟨0, ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩, rfl⟩⟩
    · rintro _ ⟨θ, _, rfl⟩
      rw [glrtNormSq_eq]
      have hre : (Complex.exp (Complex.I * (θ : ℂ)) * hermInner y x).re ≤ ‖hermInner y x‖ := by
        calc
          (Complex.exp (Complex.I * (θ : ℂ)) * hermInner y x).re
              ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) * hermInner y x‖ := Complex.re_le_norm _
          _ = ‖Complex.exp (Complex.I * (θ : ℂ))‖ * ‖hermInner y x‖ := norm_mul _ _
          _ = ‖hermInner y x‖ := by rw [Complex.norm_exp_I_mul_ofReal, one_mul]
      nlinarith

/-- GLRT noncoherent sequence detection metric
$\inf_{\beta \in \mathbb{C}} \|\mathbf{y} - \beta \mathbf{v}\|_2^2$. -/
noncomputable def glrtMetric {ι : Type*} [Fintype ι] (y v : ι → ℂ) : ℝ :=
  sInf { vecNormSq (y - β • v) | β : ℂ }

lemma glrtMetric_def {ι : Type*} [Fintype ι] (y v : ι → ℂ) :
    glrtMetric y v = sInf { vecNormSq (y - β • v) | β : ℂ } :=
  rfl

/-- Closed-form evaluation of the GLRT noncoherent detection metric for $\mathbf{v} \ne 0$:
$\inf_{\beta \in \mathbb{C}} \|\mathbf{y} - \beta \mathbf{v}\|_2^2
= \|\mathbf{y}\|_2^2 - |\mathbf{y}^H \mathbf{v}|^2 / \|\mathbf{v}\|_2^2$. -/
theorem glrtMetric_eq {ι : Type*} [Fintype ι] (y v : ι → ℂ) (hv : v ≠ 0) :
    glrtMetric y v = vecNormSq y - ‖hermInner y v‖ ^ 2 / vecNormSq v := by
  have hv_pos : 0 < vecNormSq v := (vecNormSq_pos_iff v).mpr hv
  have hv_ne : vecNormSq v ≠ 0 := hv_pos.ne'
  apply le_antisymm
  · obtain ⟨θ₀, _, halign⟩ := exists_phase_align (hermInner y v)
    set α₀ : ℝ := ‖hermInner y v‖ / vecNormSq v
    set β₀ : ℂ := (α₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))
    refine csInf_le ⟨0, ?_⟩ ⟨β₀, ?_⟩
    · rintro _ ⟨β, rfl⟩
      exact vecNormSq_nonneg _
    · rw [glrtNormSq_eq, halign]
      dsimp only [α₀]
      field_simp [hv_ne]
      ring
  · refine le_csInf ⟨vecNormSq y, ⟨0, by simp⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    have hβ_decomp : β = ((‖β‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (β.arg : ℂ)) := by
      rw [mul_comm (Complex.I : ℂ), Complex.norm_mul_exp_arg_mul_I]
    rw [hβ_decomp, glrtNormSq_eq]
    have hre : (Complex.exp (Complex.I * (β.arg : ℂ)) * hermInner y v).re ≤ ‖hermInner y v‖ := by
      calc
        (Complex.exp (Complex.I * (β.arg : ℂ)) * hermInner y v).re
            ≤ ‖Complex.exp (Complex.I * (β.arg : ℂ)) * hermInner y v‖ := Complex.re_le_norm _
        _ = ‖Complex.exp (Complex.I * (β.arg : ℂ))‖ * ‖hermInner y v‖ := norm_mul _ _
        _ = ‖hermInner y v‖ := by rw [Complex.norm_exp_I_mul_ofReal, one_mul]
    have hquad : 0 ≤ vecNormSq v * (‖β‖ - ‖hermInner y v‖ / vecNormSq v) ^ 2 :=
      mul_nonneg hv_pos.le (sq_nonneg _)
    have hstep : vecNormSq y - ‖hermInner y v‖ ^ 2 / vecNormSq v ≤
        vecNormSq y + ‖β‖ ^ 2 * vecNormSq v - 2 * ‖β‖ * ‖hermInner y v‖ := by
      have hid : vecNormSq y + ‖β‖ ^ 2 * vecNormSq v - 2 * ‖β‖ * ‖hermInner y v‖ -
          (vecNormSq y - ‖hermInner y v‖ ^ 2 / vecNormSq v) =
          vecNormSq v * (‖β‖ - ‖hermInner y v‖ / vecNormSq v) ^ 2 := by
        field_simp [hv_ne]
        ring
      linarith
    have hα_nonneg : 0 ≤ ‖β‖ := norm_nonneg β
    nlinarith

/-- Duality between beamforming codebook search and GLRT noncoherent sequence detection:
for nonzero vectors $\mathbf{v}_1, \mathbf{v}_2$, $\mathbf{v}_1$ achieves at least the SNR gain
of $\mathbf{v}_2$ if and only if $\mathbf{v}_1$ achieves at most the GLRT distance of
$\mathbf{v}_2$ with respect to $\mathbf{y} = \overline{\mathbf{H}}$. -/
theorem beamforming_duality_iff {ι : Type*} [Fintype ι] (H v₁ v₂ : ι → ℂ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    beamformingGain H v₂ ≤ beamformingGain H v₁ ↔
      glrtMetric (fun i ↦ star (H i)) v₁ ≤ glrtMetric (fun i ↦ star (H i)) v₂ := by
  rw [glrtMetric_eq _ v₁ hv₁, glrtMetric_eq _ v₂ hv₂,
    hermInner_star_eq_channelPair, hermInner_star_eq_channelPair,
    beamformingGain_def, beamformingGain_def]
  constructor <;> intro h <;> linarith

/-- Vertical channel decomposition $\hat{\mathbf{H}}_V$ extracting the entries $h^{n M_{tH}}$
($n = 0, \dots, M_{tV}-1$), indexed on $\mathrm{Fin}\,M_{tV} \times \mathrm{Fin}\,M_{tH}$. -/
def decompV {M_tV M_tH : ℕ} [NeZero M_tH] (H : Fin M_tV × Fin M_tH → ℂ) :
    Fin M_tV → ℂ :=
  fun n ↦ H (n, 0)

@[simp]
lemma decompV_apply {M_tV M_tH : ℕ} [NeZero M_tH] (H : Fin M_tV × Fin M_tH → ℂ) (n : Fin M_tV) :
    decompV H n = H (n, 0) :=
  rfl

/-- Horizontal channel decomposition $\hat{\mathbf{H}}_H$ extracting the entries $h^m$
($m = 0, \dots, M_{tH}-1$), indexed on $\mathrm{Fin}\,M_{tV} \times \mathrm{Fin}\,M_{tH}$. -/
def decompH {M_tV M_tH : ℕ} [NeZero M_tV] (H : Fin M_tV × Fin M_tH → ℂ) :
    Fin M_tH → ℂ :=
  fun m ↦ H (0, m)

@[simp]
lemma decompH_apply {M_tV M_tH : ℕ} [NeZero M_tV] (H : Fin M_tV × Fin M_tH → ℂ) (m : Fin M_tH) :
    decompH H m = H (0, m) :=
  rfl

/-- Flat-vector vertical decomposition $(\hat{\mathbf{H}}_V)_n = h^{n M_{tH}}$ on
`Fin (M_tV * M_tH)`. -/
def decompVFlat {M_tV M_tH : ℕ} [NeZero M_tH] (H : Fin (M_tV * M_tH) → ℂ) (n : Fin M_tV) : ℂ :=
  H ⟨n.1 * M_tH, by
    calc
      n.1 * M_tH < (n.1 + 1) * M_tH :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n.1) (Nat.pos_of_ne_zero (NeZero.ne M_tH))
      _ ≤ M_tV * M_tH := Nat.mul_le_mul_right M_tH (Nat.succ_le_of_lt n.2)⟩

/-- Flat-vector horizontal decomposition $(\hat{\mathbf{H}}_H)_m = h^m$ on
`Fin (M_tV * M_tH)`. -/
def decompHFlat {M_tV M_tH : ℕ} [NeZero M_tV] (H : Fin (M_tV * M_tH) → ℂ) (m : Fin M_tH) : ℂ :=
  H ⟨m.1, lt_of_lt_of_le m.2 (Nat.le_mul_of_pos_left M_tH (Nat.pos_of_ne_zero (NeZero.ne M_tV)))⟩

/-- Equivalence of product-indexed and flat-indexed vertical decompositions under
`finProdFinEquiv`. -/
lemma decompVFlat_comp_finProdFinEquiv {M_tV M_tH : ℕ} [NeZero M_tH]
    (H : Fin (M_tV * M_tH) → ℂ) :
    decompVFlat H = decompV (H ∘ finProdFinEquiv) := by
  ext n
  simp only [decompVFlat, decompV, Function.comp_apply, finProdFinEquiv, Equiv.coe_fn_mk,
    Fin.val_zero, zero_add]
  congr 1
  ext
  exact Nat.mul_comm _ _

/-- Equivalence of product-indexed and flat-indexed horizontal decompositions under
`finProdFinEquiv`. -/
lemma decompHFlat_comp_finProdFinEquiv {M_tV M_tH : ℕ} [NeZero M_tV]
    (H : Fin (M_tV * M_tH) → ℂ) :
    decompHFlat H = decompH (H ∘ finProdFinEquiv) := by
  ext m
  simp [decompHFlat, decompH, finProdFinEquiv]

/-- Under full spatial correlation $h = \alpha\,\partial(\Theta)$, the vertical decomposition
$\hat{\mathbf{H}}_V = \alpha\,\partial_V(\upsilon)$ depends solely on the vertical phase. -/
theorem decompV_fullCorrChannel (P : UPAParams) (α : ℂ) (θ φ : ℝ) :
    have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
    decompV (fullCorrChannel P α θ φ) = α • steeringV P.M_tV (spatialFreqV P θ) := by
  have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
  ext n
  simp [decompV_apply, fullCorrChannel_apply, steering3D_apply]

/-- Under full spatial correlation $h = \alpha\,\partial(\Theta)$, the horizontal decomposition
$\hat{\mathbf{H}}_H = \alpha\,\partial_H(\mu)$ depends solely on the horizontal phase. -/
theorem decompH_fullCorrChannel (P : UPAParams) (α : ℂ) (θ φ : ℝ) :
    have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
    decompH (fullCorrChannel P α θ φ) = α • steeringH P.M_tH (spatialFreqH P θ φ) := by
  have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
  ext m
  simp [decompH_apply, fullCorrChannel_apply, steering3D_apply]

/-- Exact rank-one Kronecker reconstruction of a fully correlated 3D channel from its
vertical and horizontal sub-vectors:
$\alpha \cdot h = \hat{\mathbf{H}}_V \otimes \hat{\mathbf{H}}_H$. -/
theorem smul_fullCorrChannel_eq_vecKron (P : UPAParams) (α : ℂ) (θ φ : ℝ) :
    have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
    have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
    α • fullCorrChannel P α θ φ =
      vecKron (decompV (fullCorrChannel P α θ φ)) (decompH (fullCorrChannel P α θ φ)) := by
  have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
  have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
  ext ⟨n, m⟩
  simp only [Pi.smul_apply, smul_eq_mul, fullCorrChannel_apply, steering3D_apply,
    vecKron_apply, decompV_apply, decompH_apply, steeringH_zero, steeringV_zero, one_mul, mul_one]
  ring

/-- Multiplicativity of `channelPair` under Kronecker product of vectors. -/
lemma channelPair_vecKron {M_tV M_tH : ℕ} (u_V v_V : Fin M_tV → ℂ) (u_H v_H : Fin M_tH → ℂ) :
    channelPair (vecKron u_V u_H) (vecKron v_V v_H) =
      channelPair u_V v_V * channelPair u_H v_H := by
  rw [channelPair_def, channelPair_def, channelPair_def, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum, vecKron_apply]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Multiplicativity of squared Euclidean norm under Kronecker product of vectors. -/
lemma vecNormSq_vecKron {M_tV M_tH : ℕ} (v_V : Fin M_tV → ℂ) (v_H : Fin M_tH → ℂ) :
    vecNormSq (vecKron v_V v_H) = vecNormSq v_V * vecNormSq v_H := by
  rw [vecNormSq_def, vecNormSq_def, vecNormSq_def, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum, vecKron_apply, norm_mul, mul_pow]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Multiplicativity of beamforming SNR gain on Kronecker-structured channels and codewords:
$\mathrm{gain}(\mathbf{u}_V \otimes \mathbf{u}_H, \mathbf{v}_V \otimes \mathbf{v}_H)
= \mathrm{gain}(\mathbf{u}_V, \mathbf{v}_V) \cdot \mathrm{gain}(\mathbf{u}_H, \mathbf{v}_H)$. -/
theorem beamformingGain_vecKron {M_tV M_tH : ℕ} (u_V v_V : Fin M_tV → ℂ)
    (u_H v_H : Fin M_tH → ℂ) :
    beamformingGain (vecKron u_V u_H) (vecKron v_V v_H) =
      beamformingGain u_V v_V * beamformingGain u_H v_H := by
  simp only [beamformingGain_def, channelPair_vecKron, vecNormSq_vecKron, norm_mul, mul_pow]
  exact (div_mul_div_comm (α := ℝ) _ _ _ _).symm

private lemma beamformingGain_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (H v : ι → ℂ) :
    beamformingGain (c • H) v = ‖c‖ ^ 2 * beamformingGain H v := by
  have hpair : channelPair (c • H) v = c * channelPair H v := by
    simp only [channelPair_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [beamformingGain_def, hpair, norm_mul, mul_pow]
  ring

/-- Exact decoupling theorem on fully correlated 3D channels: when $\alpha \ne 0$, any pair of
vertical and horizontal maximizers $\mathbf{w}_V^{opt} \in W_V$, $\mathbf{w}_H^{opt} \in W_H$
produces a global maximizer $\mathbf{w}^{opt} = \mathbf{w}_V^{opt} \otimes \mathbf{w}_H^{opt}$
over the entire Kronecker product codebook $W_V \otimes W_H$. -/
theorem fullCorr_joint_optimality_of_subproblems (P : UPAParams) {α : ℂ} (hα : α ≠ 0)
    (θ φ : ℝ) (W_V : Set (Fin P.M_tV → ℂ)) (W_H : Set (Fin P.M_tH → ℂ))
    {w_V : Fin P.M_tV → ℂ} {w_H : Fin P.M_tH → ℂ}
    (hopt_V : ∀ v_V ∈ W_V,
      have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
      beamformingGain (decompV (fullCorrChannel P α θ φ)) v_V ≤
        beamformingGain (decompV (fullCorrChannel P α θ φ)) w_V)
    (hopt_H : ∀ v_H ∈ W_H,
      have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
      beamformingGain (decompH (fullCorrChannel P α θ φ)) v_H ≤
        beamformingGain (decompH (fullCorrChannel P α θ φ)) w_H) :
    ∀ v_V ∈ W_V, ∀ v_H ∈ W_H,
      beamformingGain (fullCorrChannel P α θ φ) (vecKron v_V v_H) ≤
        beamformingGain (fullCorrChannel P α θ φ) (vecKron w_V w_H) := by
  have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
  have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
  have hgain_eq : ∀ u_V u_H,
      beamformingGain (fullCorrChannel P α θ φ) (vecKron u_V u_H) =
        ‖α‖⁻¹ ^ 2 *
          (beamformingGain (decompV (fullCorrChannel P α θ φ)) u_V *
            beamformingGain (decompH (fullCorrChannel P α θ φ)) u_H) := by
    intro u_V u_H
    have hsmul : fullCorrChannel P α θ φ =
        α⁻¹ • vecKron (decompV (fullCorrChannel P α θ φ))
          (decompH (fullCorrChannel P α θ φ)) := by
      rw [← smul_fullCorrChannel_eq_vecKron, inv_smul_smul₀ hα]
    conv_lhs => rw [hsmul]
    rw [beamformingGain_smul_left, beamformingGain_vecKron, norm_inv]
  intro v_V hv_V v_H hv_H
  rw [hgain_eq v_V v_H, hgain_eq w_V w_H]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact mul_le_mul (hopt_V v_V hv_V) (hopt_H v_H hv_H)
    (beamformingGain_nonneg _ _) (beamformingGain_nonneg _ _)

end Papers.arxiv_1605_00724
