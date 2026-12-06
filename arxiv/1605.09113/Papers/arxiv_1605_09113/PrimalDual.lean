module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Feng Pang and Yuping Duan,
   "Primal-dual method to the minimized surface regularization for image restoration",
   arXiv:1605.09113v1 (Image_restoration_by_Pang_.tex), https://arxiv.org/abs/1605.09113v1.
   Original paper copyright (c) 2016 Zhi-Feng Pang and Yuping Duan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_1605_09113.SaddleDuality

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Minimax Interchange, Proximal Subproblems, and Primal–Dual Convergence

Section 2 (minimax interchange for `(7)`, primal FFT proximal identity `(8)`, dual subproblem
`(9)`, and Theorem 2.1 / Equation `(10)`) and Section 4 (unique global minimizer under injective
blur) of Zhi-Feng Pang and Yuping Duan, *"Primal-dual method to the minimized surface regularization
for image restoration"* (`arXiv:1605.09113v1`,
`Image_restoration_by_Pang_.tex`, lines 310–378, 515–518):

1. **KKT saddle attainment, strong minimax interchange, and unique global minimizer**:
   - Unconditional nonemptiness of the Chambolle–Pock KKT zero set
     (`Papers.arxiv_1605_09113.nonempty_zeroSet_discreteKKT`) and strong minimax interchange
     $\inf_{u \in X} \sup_{\mathbf{p} \in \mathcal{K}} \mathcal{L}(u, \mathbf{p}) =
      \sup_{\mathbf{p} \in \mathcal{K}} \inf_{u \in X} \mathcal{L}(u, \mathbf{p})$
     (`Papers.arxiv_1605_09113.exists_saddlePoint_and_minimax_interchange`), plus uniqueness of the
     global minimizer under injective blur
     (`Papers.arxiv_1605_09113.unique_minimizer_of_injective_blur`).
2. **Exact proximal characterizations of the primal `(8)` and dual subproblems**:
   - Identification of `Papers.arxiv_1605_09113.fftPrimalStep` `(8)` with
     `Optimization.chambollePockPrimalStep`
     (`Papers.arxiv_1605_09113.fftPrimalStep_eq_chambollePockPrimalStep`) and pixelwise
     decomposition of $\mathrm{prox}_{\sigma G_\alpha^*}$
     (`Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual`), recovering `(9)` at
     $\alpha = 0, \mathbf{p} = \mathbf{0}$
     (`Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual_zero_alpha_eq_paperDualStep`).
3. **Global convergence of the Chambolle–Pock primal–dual restoration scheme (Theorem 2.1,
   TeX label `th21`, and repaired Equation `(10)`, TeX label `26`)**:
   - Unconditional convergence (`Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_saddle_and_min`)
     of `Papers.arxiv_1605_09113.repairedPrimalDualIter` for every $N \ge 1$, $\alpha \ge 0$,
     $\lambda > 0$, $\tau, \sigma > 0$ with $\tau \sigma < 1/8$, kernel $k$, image $f$, and
     $(u^0, \mathbf{p}^0)$ to a saddle point $(u^*, \mathbf{p}^*)$ of `(7)` and global minimizer
     $u^*$ of `(6)`, with a $2 \times 2$ witness
     (`Papers.arxiv_1605_09113.repairedPrimalDual_nonvacuity_witness`).
4. **Compiled-source statement discrepancies (`README.md#formalization-notes`)**:
   - Counterexamples for the literal $\|\cdot\|_X$ norm in `(6)`
     (`Papers.arxiv_1605_09113.literal_eq22_norm_ne_saddle_sup_counterexample`), boundary
     subgradients of $\chi_{\mathcal{K}}$
     (`Papers.arxiv_1605_09113.subdifferential_charIndicator_dualUnitBall_nonzero_witness`), and
     period-2 boundary oscillation / fixed-zero stalling in `(10)` (TeX label `26`)
     (`Papers.arxiv_1605_09113.literal_eq26_oscillation_counterexample`,
     `Papers.arxiv_1605_09113.literal_zero_dual_bar_not_minimizer_counterexample`).

## Main declarations

* `Papers.arxiv_1605_09113.nonempty_zeroSet_discreteKKT`,
  `Papers.arxiv_1605_09113.exists_saddlePoint_and_minimax_interchange`,
  `Papers.arxiv_1605_09113.unique_minimizer_of_injective_blur`
* `Papers.arxiv_1605_09113.fftPrimalStep_eq_chambollePockPrimalStep`,
  `Papers.arxiv_1605_09113.pixelwiseDualProx`,
  `Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual`,
  `Papers.arxiv_1605_09113.paperDualStep`,
  `Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual_zero_alpha_eq_proj`,
  `Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual_zero_alpha_eq_paperDualStep`
* `Papers.arxiv_1605_09113.repairedPrimalDualStep`,
  `Papers.arxiv_1605_09113.repairedPrimalDualIter`,
  `Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_saddle_and_min`,
  `Papers.arxiv_1605_09113.repairedPrimalDual_nonvacuity_witness`
* `Papers.arxiv_1605_09113.literal_eq22_norm_ne_saddle_sup_counterexample`,
  `Papers.arxiv_1605_09113.subdifferential_charIndicator_dualUnitBall_nonzero_witness`,
  `Papers.arxiv_1605_09113.literalEq26Step`, `Papers.arxiv_1605_09113.literalEq26Iter`,
  `Papers.arxiv_1605_09113.literal_eq26_oscillation_counterexample`,
  `Papers.arxiv_1605_09113.literal_zero_dual_bar_not_minimizer_counterexample`

## Source correspondence

* Minimax interchange for `(7)` (line 314):
  `Papers.arxiv_1605_09113.exists_saddlePoint_and_minimax_interchange`.
* Equations `(8)` and `(9)` (lines 316–357):
  `Papers.arxiv_1605_09113.fftPrimalStep_eq_chambollePockPrimalStep`,
  `Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual`,
  `Papers.arxiv_1605_09113.paperDualStep`,
  `Papers.arxiv_1605_09113.proximalOp_discreteSmoothedTVDual_zero_alpha_eq_paperDualStep`,
  `Papers.arxiv_1605_09113.subdifferential_charIndicator_dualUnitBall_nonzero_witness`.
* Theorem 2.1 (TeX label `th21`) / Equation `(10)` (TeX label `26`) and Section 4 global minimizer
  uniqueness (lines 360–374, 517):
  `Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_saddle_and_min`,
  `Papers.arxiv_1605_09113.unique_minimizer_of_injective_blur`,
  `Papers.arxiv_1605_09113.repairedPrimalDual_nonvacuity_witness`,
  `Papers.arxiv_1605_09113.literal_eq26_oscillation_counterexample`,
  `Papers.arxiv_1605_09113.literal_zero_dual_bar_not_minimizer_counterexample`.

## Formalization notes

Line 351 states $\partial \chi_{\mathcal{K}}(\mathbf{p}) = 0$ (with a reversed-variable typo in the
inline subgradient set-builder) and `(9)`/`(10)` substitute a projected-gradient dual step for
$\mathrm{prox}_{\sigma G_\alpha^*}$ while line 361 writes $\overline{\mathbf{p}}^k = \mathbf{0}$.
For $\alpha > 0$, the literal dual update in `(10)` can oscillate with period 2 on the unit sphere
even when $\tau\sigma < 1/8$ (`Papers.arxiv_1605_09113.literal_eq26_oscillation_counterexample`);
replacing it by the exact radial dual proximal step `Papers.arxiv_1605_09113.pixelwiseDualProx`
yields unconditional convergence
(`Papers.arxiv_1605_09113.tendsto_repairedPrimalDual_saddle_and_min`). See
`README.md#formalization-notes` for details.
-/

public section

open Filter Optimization Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_1605_09113

/-! ### 1. KKT Saddle Attainment, Minimax Interchange, and Unique Global Minimizers -/

/-- **Unconditional nonemptiness of the Chambolle–Pock KKT zero set**: for any $N$, `0 ≤ α`,
`0 < lam`, periodic kernel $k$, and observed image $f$, there exists $(u^*, \mathbf{p}^*)$ in
`MonotoneOperator.zeroSet (chambollePockKKTOp ...)` (obtained from `exists_discrete_minimizer` and
the Moreau–Rockafellar chain rule). -/
theorem nonempty_zeroSet_discreteKKT {N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (k : Grid2D N → ℝ) (f : ImageSpace N) :
    (MonotoneOperator.zeroSet
      (chambollePockKKTOp (discreteDataFidelityEReal lam k f)
        (discreteSmoothedTVDual α) (discreteGrad N))).Nonempty := by
  obtain ⟨uStar, hmin⟩ := exists_discrete_minimizer hα hlam k f
  let F := discreteDataFidelityEReal lam k f
  let G : GradFieldSpace N → EReal := fun w ↦ (discreteSmoothedTV α w : EReal)
  let L := discreteGrad N
  have hF_reg := regularity_discreteDataFidelityEReal hlam.le k f
  have hG_prop := isProperPotential_discreteSmoothedTV_ereal (N := N) α
  have hG_conv := convex_epigraph_discreteSmoothedTV_ereal (N := N) hα
  have hFG_prop : IsProperPotential (fun u ↦ F u + G (L u)) :=
    ⟨fun u ↦ by
        dsimp only [F, G]
        rw [discreteDataFidelityEReal_def, ← EReal.coe_add]
        exact EReal.coe_ne_bot _,
      0, by
        dsimp only [F, G]
        rw [discreteDataFidelityEReal_def, ← EReal.coe_add]
        exact EReal.coe_ne_top _⟩
  have hmin_ereal : IsMinOn (fun u ↦ F u + G (L u)) Set.univ uStar := by
    rw [isMinOn_univ_iff] at hmin ⊢
    intro u
    dsimp only [F, G]
    rw [discreteDataFidelityEReal_def, discreteDataFidelityEReal_def, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [discreteRestorationEnergy_def] using hmin u
  have h0_sub : (0 : ImageSpace N) ∈
      TauCeti.subdifferential (innerₗ (ImageSpace N)) (fun u ↦ F u + G (L u)) uStar :=
    (zero_mem_subdifferential_iff_isMinOn (innerₗ (ImageSpace N)) hFG_prop).mpr hmin_ereal
  have hqual : ∃ x₀ : ImageSpace N, F x₀ ≠ ⊤ ∧ G (L x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (L x₀), G w ≤ M := by
    refine ⟨0, by dsimp only [F]; rw [discreteDataFidelityEReal_def]; exact EReal.coe_ne_top _,
      EReal.coe_ne_top _, discreteSmoothedTV α (L 0) + 1, ?_⟩
    have hopen : IsOpen {w : GradFieldSpace N | discreteSmoothedTV α w <
        discreteSmoothedTV α (L 0) + 1} :=
      isOpen_lt (continuous_discreteSmoothedTV α) continuous_const
    have hmem0 : L 0 ∈ {w : GradFieldSpace N | discreteSmoothedTV α w <
        discreteSmoothedTV α (L 0) + 1} := lt_add_one (discreteSmoothedTV α (L 0))
    exact Filter.mem_of_superset (hopen.mem_nhds hmem0) fun w hw ↦
      EReal.coe_le_coe_iff.mpr (le_of_lt hw)
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq L hF_reg.2.1 hG_conv hF_reg.1.ne_bot
    hG_prop.ne_bot hqual] at h0_sub
  obtain ⟨gF, hgF, _, ⟨pStar, hpStar_G, rfl⟩, hsum0⟩ := h0_sub
  have hgF_eq : -L.adjoint pStar = gF :=
    (eq_neg_of_add_eq_zero_left hsum0).symm
  have hpStar_GStar : L uStar ∈
      TauCeti.subdifferential (innerₗ (GradFieldSpace N)) (discreteSmoothedTVDual α) pStar := by
    have hconj_eq : discreteSmoothedTVDual (N := N) α =
        TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N)) G :=
      funext fun p ↦ (fenchelConjugate_discreteSmoothedTV hα p).symm
    rw [hconj_eq]
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ (GradFieldSpace N)) hpStar_G
  exact ⟨WithLp.toLp 2 (uStar, pStar), mem_zeroSet_chambollePockKKTOp_iff.mpr
    ⟨hgF_eq.symm ▸ hgF, hpStar_GStar⟩⟩

/-- **Saddle-point attainment and strong minimax interchange**: for `0 ≤ α` and `0 < lam`, there
exists a saddle point $(u^*, \mathbf{p}^*) \in X \times \mathcal{K}$ such that $u^*$ globally
minimizes `discreteRestorationEnergy` and the primal inf-sup and dual sup-inf values coincide:
$$\inf_{u \in X} \sup_{\mathbf{p} \in \mathcal{K}} \mathcal{L}(u, \mathbf{p}) =
  \mathcal{L}(u^*, \mathbf{p}^*) =
  \sup_{\mathbf{p} \in \mathcal{K}} \inf_{u \in X} \mathcal{L}(u, \mathbf{p}).$$ -/
theorem exists_saddlePoint_and_minimax_interchange {N : ℕ} {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) (k : Grid2D N → ℝ) (f : ImageSpace N) :
    ∃ (uStar : ImageSpace N) (pStar : GradFieldSpace N),
      IsDiscreteSaddlePoint α lam k f uStar pStar ∧
      IsMinOn (discreteRestorationEnergy α lam k f) Set.univ uStar ∧
      discreteSaddleLagrangian α lam k f uStar pStar =
        discreteRestorationEnergy α lam k f uStar ∧
      (⨅ u : ImageSpace N, ⨆ p ∈ dualUnitBall N,
          (discreteSaddleLagrangian α lam k f u p : EReal)) =
        (discreteSaddleLagrangian α lam k f uStar pStar : EReal) ∧
      (⨆ p ∈ dualUnitBall N, ⨅ u : ImageSpace N,
          (discreteSaddleLagrangian α lam k f u p : EReal)) =
        (discreteSaddleLagrangian α lam k f uStar pStar : EReal) := by
  obtain ⟨zStar, hzStar⟩ := nonempty_zeroSet_discreteKKT hα hlam k f
  set uStar := zStar.ofLp.1
  set pStar := zStar.ofLp.2
  have hsaddle := isDiscreteSaddlePoint_of_mem_zeroSet_kkt α lam k f hzStar
  obtain ⟨hpStar_mem, hDual, hPrimal⟩ := isDiscreteSaddlePoint_iff.mp hsaddle
  have hconj_eq : discreteSmoothedTVDual (N := N) α =
      TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
        (fun w ↦ (discreteSmoothedTV α w : EReal)) :=
    funext fun p ↦ (fenchelConjugate_discreteSmoothedTV hα p).symm
  have hzStar' : zStar ∈ MonotoneOperator.zeroSet
      (chambollePockKKTOp (discreteDataFidelityEReal lam k f)
        (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
          (fun w ↦ (discreteSmoothedTV α w : EReal))) (discreteGrad N)) := by
    rwa [← hconj_eq]
  have hmin_ereal := isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp
    (isProperPotential_discreteSmoothedTV_ereal α)
    (convex_epigraph_discreteSmoothedTV_ereal hα)
    (lowerSemicontinuous_discreteSmoothedTV_ereal α) hzStar'
  have hmin : IsMinOn (discreteRestorationEnergy α lam k f) Set.univ uStar := by
    rw [isMinOn_univ_iff] at hmin_ereal ⊢
    intro u
    have hu := hmin_ereal u
    rw [discreteDataFidelityEReal_def, discreteDataFidelityEReal_def, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    simpa [uStar, discreteRestorationEnergy_def] using hu
  obtain ⟨⟨pMax, hpMax_mem, hpMax_eq, _⟩, _⟩ :=
    discreteRestorationEnergy_eq_sSup_saddle hα lam k f uStar
  have hval_eq : discreteSaddleLagrangian α lam k f uStar pStar =
      discreteRestorationEnergy α lam k f uStar := by
    have hle1 := hDual pMax hpMax_mem
    obtain ⟨⟨_, _, hp_ub_eq, hp_ub⟩, _⟩ :=
      discreteRestorationEnergy_eq_sSup_saddle hα lam k f uStar
    have hle2 := (hp_ub pStar hpStar_mem).trans_eq hp_ub_eq
    linarith
  set val : EReal := (discreteSaddleLagrangian α lam k f uStar pStar : EReal)
  have hinfsup : (⨅ u : ImageSpace N, ⨆ p ∈ dualUnitBall N,
      (discreteSaddleLagrangian α lam k f u p : EReal)) = val := by
    refine le_antisymm ?_ ?_
    · refine iInf_le_of_le uStar (iSup₂_le fun p hp ↦ ?_)
      exact EReal.coe_le_coe_iff.mpr (hDual p hp)
    · refine le_iInf fun u ↦ le_iSup₂_of_le pStar hpStar_mem ?_
      exact EReal.coe_le_coe_iff.mpr (hPrimal u)
  have hsupinf : (⨆ p ∈ dualUnitBall N, ⨅ u : ImageSpace N,
      (discreteSaddleLagrangian α lam k f u p : EReal)) = val := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ iInf_le_of_le uStar ?_
      exact EReal.coe_le_coe_iff.mpr (hDual p hp)
    · refine le_iSup₂_of_le pStar hpStar_mem (le_iInf fun u ↦ ?_)
      exact EReal.coe_le_coe_iff.mpr (hPrimal u)
  exact ⟨uStar, pStar, isDiscreteSaddlePoint_iff.mpr ⟨hpStar_mem, hDual, hPrimal⟩,
    hmin, hval_eq, hinfsup, hsupinf⟩

/-- **Uniqueness of the global minimizer under injective blur**: when `0 ≤ α`, `0 < lam`, and
`bccbBlurCLM k` is injective (e.g. denoising $K = I$ or invertible periodic blur), any two global
minimizers of `discreteRestorationEnergy α lam k f` are equal. -/
theorem unique_minimizer_of_injective_blur {N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    {k : Grid2D N → ℝ} (hinj : Function.Injective (bccbBlurCLM k)) {f u₁ u₂ : ImageSpace N}
    (hu₁ : IsMinOn (discreteRestorationEnergy α lam k f) Set.univ u₁)
    (hu₂ : IsMinOn (discreteRestorationEnergy α lam k f) Set.univ u₂) :
    u₁ = u₂ := by
  let K := bccbBlurCLM k
  let mid : ImageSpace N := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  have h12 : discreteRestorationEnergy α lam k f u₁ =
      discreteRestorationEnergy α lam k f u₂ :=
    le_antisymm (isMinOn_univ_iff.mp hu₁ u₂) (isMinOn_univ_iff.mp hu₂ u₁)
  have hmin_le : discreteRestorationEnergy α lam k f u₁ ≤
      discreteRestorationEnergy α lam k f mid :=
    isMinOn_univ_iff.mp hu₁ mid
  have htv_mid : discreteSmoothedTV α (discreteGrad N mid) ≤
      (1 / 2 : ℝ) * discreteSmoothedTV α (discreteGrad N u₁) +
        (1 / 2 : ℝ) * discreteSmoothedTV α (discreteGrad N u₂) := by
    have hmap : discreteGrad N mid =
        (1 / 2 : ℝ) • discreteGrad N u₁ + (1 / 2 : ℝ) • discreteGrad N u₂ := by
      simp [mid, map_add, map_smul]
    rw [hmap]
    exact (convexOn_discreteSmoothedTV hα).2 trivial trivial
      (by norm_num) (by norm_num) (by norm_num)
  have hpara : ‖K mid - f‖ ^ 2 =
      (1 / 2 : ℝ) * ‖K u₁ - f‖ ^ 2 + (1 / 2 : ℝ) * ‖K u₂ - f‖ ^ 2 -
        (1 / 4 : ℝ) * ‖K u₁ - K u₂‖ ^ 2 := by
    let a := K u₁ - f
    let b := K u₂ - f
    have hmid_ab : K mid - f = (1 / 2 : ℝ) • (a + b) := by
      dsimp only [mid, a, b]; rw [map_add, map_smul, map_smul]; module
    have hdiff_ab : K u₁ - K u₂ = a - b := by dsimp only [a, b]; abel
    have h1 := norm_add_sq_real a b
    have h2 := norm_sub_sq_real a b
    have h3 : ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 = (1 / 4 : ℝ) * ‖a + b‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
    rw [hmid_ab, hdiff_ab, h3]
    linarith
  have hfid_mid : discreteDataFidelity lam k f mid =
      (1 / 2 : ℝ) * discreteDataFidelity lam k f u₁ +
        (1 / 2 : ℝ) * discreteDataFidelity lam k f u₂ -
        (lam / 8) * ‖K u₁ - K u₂‖ ^ 2 := by
    simp only [discreteDataFidelity_def]
    change (lam / 2) * ‖K mid - f‖ ^ 2 =
      (1 / 2 : ℝ) * ((lam / 2) * ‖K u₁ - f‖ ^ 2) +
        (1 / 2 : ℝ) * ((lam / 2) * ‖K u₂ - f‖ ^ 2) - (lam / 8) * ‖K u₁ - K u₂‖ ^ 2
    rw [hpara]; ring
  have hsq_le : (lam / 8) * ‖K u₁ - K u₂‖ ^ 2 ≤ 0 := by
    rw [discreteRestorationEnergy_def, discreteRestorationEnergy_def] at hmin_le
    rw [discreteRestorationEnergy_def, discreteRestorationEnergy_def] at h12
    linarith
  have hKu : K u₁ = K u₂ := by
    have h0 : ‖K u₁ - K u₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le (by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  exact hinj hKu

/-! ### 2. Exact Proximal Characterizations of Primal `(8)` and Dual Subproblems -/

/-- **Equivalence of the 2D FFT primal solver and Chambolle–Pock's primal proximal step**:
for `0 ≤ lam` and `0 < τ`, `fftPrimalStep lam τ k f u p` coincides identically with
`chambollePockPrimalStep (discreteDataFidelityEReal lam k f) (discreteGrad N) τ (u, p)`. -/
theorem fftPrimalStep_eq_chambollePockPrimalStep {N : ℕ} [NeZero N] {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (k : Grid2D N → ℝ) (f u : ImageSpace N)
    (p : GradFieldSpace N) :
    fftPrimalStep lam τ k f u p =
      chambollePockPrimalStep (discreteDataFidelityEReal lam k f) (discreteGrad N) τ (u, p) := by
  have hF_reg := regularity_discreteDataFidelityEReal hlam k f
  have hτ_pos : (0 : ℝ≥0) < Real.toNNReal τ := Real.toNNReal_pos.mpr hτ
  have hτ_coe : (Real.toNNReal τ : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  rw [chambollePockPrimalStep_def,
    eq_proximalOp_iff_mem_subdifferential hF_reg.1 hF_reg.2.1 hF_reg.2.2 hτ_pos,
    subdifferential_discreteDataFidelityEReal hlam, adjoint_discreteGrad, neg_apply,
    smul_neg, sub_neg_eq_add, hτ_coe]
  obtain ⟨heq, _⟩ := fftPrimalStep_solves_implicit_system hlam hτ.le k f u p
  let uNext := fftPrimalStep lam τ k f u p
  have h1 : (u + τ • discreteDiv N p) - uNext =
      τ • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k uNext - f)) := by
    change u - uNext = τ • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k uNext - f) -
      discreteDiv N p) at heq
    calc (u + τ • discreteDiv N p) - uNext
        = (u - uNext) + τ • discreteDiv N p := by abel
      _ = τ • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k uNext - f) - discreteDiv N p) +
            τ • discreteDiv N p := by rw [heq]
      _ = τ • (lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k uNext - f)) := by
            rw [smul_sub, sub_add_cancel]
  change τ⁻¹ • ((u + τ • discreteDiv N p) - uNext) = _
  rw [h1, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-- Pixelwise exact dual proximal operator on `GradFieldSpace N`: applies
`VariationalAnalysis.proximalOp (smoothedNormDual α) (Real.toNNReal σ)` independently at each
pixel $q \in \mathrm{Grid2D}\,N$. -/
noncomputable def pixelwiseDualProx {N : ℕ} (α σ : ℝ) (w : GradFieldSpace N) :
    GradFieldSpace N :=
  WithLp.toLp 2 fun q ↦ proximalOp (smoothedNormDual α) (Real.toNNReal σ) (w.ofLp q)

/-- Definitional formula for `Papers.arxiv_1605_09113.pixelwiseDualProx`. -/
theorem pixelwiseDualProx_def {N : ℕ} (α σ : ℝ) (w : GradFieldSpace N) :
    pixelwiseDualProx α σ w =
      WithLp.toLp 2 fun q ↦ proximalOp (smoothedNormDual α) (Real.toNNReal σ) (w.ofLp q) := by rfl

@[simp, grind =]
theorem pixelwiseDualProx_apply {N : ℕ} (α σ : ℝ) (w : GradFieldSpace N) (q : Grid2D N) :
    (pixelwiseDualProx α σ w).ofLp q =
      proximalOp (smoothedNormDual α) (Real.toNNReal σ) (w.ofLp q) := by rfl

/-- **Separability of the dual proximal operator**: for `0 ≤ α` and `0 < σ`, the Hilbert proximal
operator of `discreteSmoothedTVDual α` on `GradFieldSpace N` equals `pixelwiseDualProx α σ`. -/
theorem proximalOp_discreteSmoothedTVDual {N : ℕ} {α σ : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ)
    (w : GradFieldSpace N) :
    proximalOp (discreteSmoothedTVDual α) (Real.toNNReal σ) w = pixelwiseDualProx α σ w := by
  have hGStar_reg := regularity_discreteSmoothedTVDual (N := N) hα
  have hσ_pos : (0 : ℝ≥0) < Real.toNNReal σ := Real.toNNReal_pos.mpr hσ
  symm
  rw [eq_proximalOp_iff_mem_subdifferential hGStar_reg.1 hGStar_reg.2.1 hGStar_reg.2.2 hσ_pos]
  let p := pixelwiseDualProx α σ w
  have hp_sub (q : Grid2D N) :
      ((Real.toNNReal σ : ℝ)⁻¹ • (w.ofLp q - p.ofLp q)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (smoothedNormDual α)
          (p.ofLp q) :=
    smul_sub_proximalOp_mem_subdifferential (isProperPotential_smoothedNormDual α)
      (convex_epigraph_smoothedNormDual hα) (lowerSemicontinuous_smoothedNormDual hα) hσ_pos
      (w.ofLp q)
  have hp_mem : p ∈ dualUnitBall N := mem_dualUnitBall_iff.mpr fun q ↦ by
    by_contra hgt
    exact TauCeti.ne_top_of_mem_subdifferential _ (hp_sub q)
      (smoothedNormDual_of_one_lt_norm (lt_of_not_ge hgt))
  rw [TauCeti.mem_subdifferential_iff, discreteSmoothedTVDual_of_mem hp_mem]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  by_cases hz : z ∈ dualUnitBall N
  · rw [discreteSmoothedTVDual_of_mem hz, innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff,
      show ⟪z - p, (Real.toNNReal σ : ℝ)⁻¹ • (w - p)⟫_ℝ =
        ∑ q : Grid2D N, ⟪z.ofLp q - p.ofLp q,
          (Real.toNNReal σ : ℝ)⁻¹ • (w.ofLp q - p.ofLp q)⟫_ℝ by
        rw [PiLp.inner_apply]; rfl,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hq_mem := hp_sub q
    rw [TauCeti.mem_subdifferential_iff] at hq_mem
    have hq := hq_mem.2.2 (z.ofLp q)
    rw [smoothedNormDual_of_norm_le (mem_dualUnitBall_iff.mp hp_mem q),
      smoothedNormDual_of_norm_le (mem_dualUnitBall_iff.mp hz q),
      innerₗ_apply_apply, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hq
    exact hq
  · rw [discreteSmoothedTVDual_of_notMem hz]; exact le_top

/-- The literal projected-gradient dual update formula:
$$\mathbf{p}^{k+1}_u(q) =
  \frac{\mathbf{p}_q + \sigma\bigl((\nabla u)_q \sqrt{1 - \|\mathbf{p}_q\|_2^2} -
        \sqrt{\alpha}\,\mathbf{p}_q\bigr)}
       {\max\bigl\{1,\, \bigl\|\mathbf{p}_q + \sigma\bigl((\nabla u)_q
        \sqrt{1 - \|\mathbf{p}_q\|_2^2} - \sqrt{\alpha}\,\mathbf{p}_q\bigr)\bigr\|_2\bigr\}}.$$ -/
noncomputable def paperDualStep {N : ℕ} (α σ : ℝ) (u : ImageSpace N) (p : GradFieldSpace N) :
    GradFieldSpace N :=
  WithLp.toLp 2 fun q ↦
    let step := p.ofLp q + σ • (Real.sqrt (1 - ‖p.ofLp q‖ ^ 2) • (discreteGrad N u).ofLp q -
      Real.sqrt α • p.ofLp q)
    (max 1 ‖step‖)⁻¹ • step

/-- Definitional formula for `Papers.arxiv_1605_09113.paperDualStep`. -/
theorem paperDualStep_def {N : ℕ} (α σ : ℝ) (u : ImageSpace N) (p : GradFieldSpace N) :
    paperDualStep α σ u p =
      WithLp.toLp 2 fun q ↦
        let step := p.ofLp q + σ • (Real.sqrt (1 - ‖p.ofLp q‖ ^ 2) • (discreteGrad N u).ofLp q -
          Real.sqrt α • p.ofLp q)
        (max 1 ‖step‖)⁻¹ • step := by rfl

/-- **Specialization at $\alpha = 0$ (ROF limit)**: when $\alpha = 0$ and $\sigma > 0$,
`proximalOp (discreteSmoothedTVDual 0) σ (p + σ • discreteGrad N u)` is pixelwise Euclidean
projection onto $\mathcal{K}$, matching Chambolle–Pock's ROF dual step everywhere. -/
theorem proximalOp_discreteSmoothedTVDual_zero_alpha_eq_proj {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u : ImageSpace N) (p : GradFieldSpace N) (q : Grid2D N) :
    (proximalOp (discreteSmoothedTVDual 0) (Real.toNNReal σ)
      (p + σ • discreteGrad N u)).ofLp q =
      (max 1 ‖p.ofLp q + σ • (discreteGrad N u).ofLp q‖)⁻¹ •
        (p.ofLp q + σ • (discreteGrad N u).ofLp q) := by
  rw [proximalOp_discreteSmoothedTVDual le_rfl hσ, pixelwiseDualProx_apply,
    proximalOp_smoothedNormDual_zero_alpha (Real.toNNReal_pos.mpr hσ)]
  rfl

/-- At $\alpha = 0$ and $\mathbf{p} = \mathbf{0}$, `paperDualStep 0 σ u 0` coincides with the
exact dual proximal step `proximalOp (discreteSmoothedTVDual 0) σ (0 + σ • ∇u)`. -/
theorem proximalOp_discreteSmoothedTVDual_zero_alpha_eq_paperDualStep {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u : ImageSpace N) :
    proximalOp (discreteSmoothedTVDual 0) (Real.toNNReal σ) ((0 : GradFieldSpace N) +
      σ • discreteGrad N u) = paperDualStep 0 σ u 0 := by
  ext q i
  have h := proximalOp_discreteSmoothedTVDual_zero_alpha_eq_proj hσ u 0 q
  rw [h, paperDualStep_def]
  simp

/-! ### 3. Repaired Theorem 2.1 `(10)`: Global Convergence of the Primal–Dual Algorithm -/

/-- Repaired primal–dual update step for Equation `(10)` (TeX label `26`) of Theorem 2.1
(TeX label `th21`), using the exact dual proximal map `pixelwiseDualProx α σ`:
1. $u^{k+1} = \mathrm{fftPrimalStep}(\lambda, \tau, k, f, u^k, \mathbf{p}^k)$,
2. $\bar{u}^k = 2 u^{k+1} - u^k$,
3. $\mathbf{p}^{k+1} = \mathrm{pixelwiseDualProx}(\alpha, \sigma)
     (\mathbf{p}^k + \sigma \nabla \bar{u}^k)$. -/
noncomputable def repairedPrimalDualStep {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) (z : WithLp 2 (ImageSpace N × GradFieldSpace N)) :
    WithLp 2 (ImageSpace N × GradFieldSpace N) :=
  let uNext := fftPrimalStep lam τ k f z.ofLp.1 z.ofLp.2
  let uBar := (2 : ℝ) • uNext - z.ofLp.1
  let pNext := pixelwiseDualProx α σ (z.ofLp.2 + σ • discreteGrad N uBar)
  WithLp.toLp 2 (uNext, pNext)

/-- Definitional formula for `Papers.arxiv_1605_09113.repairedPrimalDualStep`. -/
theorem repairedPrimalDualStep_def {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) (z : WithLp 2 (ImageSpace N × GradFieldSpace N)) :
    repairedPrimalDualStep α lam τ σ k f z =
      let uNext := fftPrimalStep lam τ k f z.ofLp.1 z.ofLp.2
      let uBar := (2 : ℝ) • uNext - z.ofLp.1
      let pNext := pixelwiseDualProx α σ (z.ofLp.2 + σ • discreteGrad N uBar)
      WithLp.toLp 2 (uNext, pNext) := by rfl

/-- Repaired primal–dual iterate sequence starting from any initial pair `(u₀, p₀)` (in particular
`u₀ = f, p₀ = 0`). -/
noncomputable def repairedPrimalDualIter {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    WithLp 2 (ImageSpace N × GradFieldSpace N) :=
  (repairedPrimalDualStep α lam τ σ k f)^[n] (WithLp.toLp 2 (u₀, p₀))

/-- Definitional formula for `Papers.arxiv_1605_09113.repairedPrimalDualIter`. -/
theorem repairedPrimalDualIter_def {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    repairedPrimalDualIter α lam τ σ k f u₀ p₀ n =
      (repairedPrimalDualStep α lam τ σ k f)^[n] (WithLp.toLp 2 (u₀, p₀)) := by rfl

@[simp, grind =]
theorem repairedPrimalDualIter_zero {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) :
    repairedPrimalDualIter α lam τ σ k f u₀ p₀ 0 = WithLp.toLp 2 (u₀, p₀) := by rfl

@[simp, grind =]
theorem repairedPrimalDualIter_succ {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    repairedPrimalDualIter α lam τ σ k f u₀ p₀ (n + 1) =
      repairedPrimalDualStep α lam τ σ k f (repairedPrimalDualIter α lam τ σ k f u₀ p₀ n) :=
  Function.iterate_succ_apply' _ n _

/-- Exact identification of `repairedPrimalDualStep` with `Optimization.chambollePockStep`. -/
theorem repairedPrimalDualStep_eq_chambollePockStep {N : ℕ} [NeZero N] {α lam τ σ : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hτ : 0 < τ) (hσ : 0 < σ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) (z : WithLp 2 (ImageSpace N × GradFieldSpace N)) :
    repairedPrimalDualStep α lam τ σ k f z =
      chambollePockStep (discreteDataFidelityEReal lam k f) (discreteSmoothedTVDual α)
        (discreteGrad N) τ σ z := by
  rw [repairedPrimalDualStep_def, chambollePockStep_def]
  have h1 := fftPrimalStep_eq_chambollePockPrimalStep hlam hτ k f z.ofLp.1 z.ofLp.2
  dsimp only
  rw [h1, chambollePockDualStep_def, proximalOp_discreteSmoothedTVDual hα hσ]

/-- **Global convergence of the repaired primal–dual iteration (Theorem 2.1, TeX label `th21`,
and Equation `(10)`, TeX label `26`)**: for any grid size $N \ge 1$
(`[NeZero N]`), smoothing parameter `0 ≤ α` (covering both $\alpha > 0$ minimized-surface
regularization and $\alpha = 0$ ROF total variation), fidelity weight `0 < lam`, step sizes
`0 < τ`, `0 < σ` satisfying `τ * σ < 1 / 8`, periodic blur kernel $k$, degraded image $f$, and
initial state `(u₀, p₀)` (in particular `u₀ = f, p₀ = 0`), the sequence
`repairedPrimalDualIter α lam τ σ k f u₀ p₀` converges to a saddle point $(u^*, \mathbf{p}^*)$
(`IsDiscreteSaddlePoint`) such that $u^*$ globally minimizes `discreteRestorationEnergy`. -/
theorem tendsto_repairedPrimalDual_saddle_and_min {N : ℕ} [NeZero N] {α lam τ σ : ℝ}
    (hα : 0 ≤ α) (hlam : 0 < lam) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ < 1 / 8)
    (k : Grid2D N → ℝ) (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) :
    ∃ (uStar : ImageSpace N) (pStar : GradFieldSpace N),
      Tendsto (repairedPrimalDualIter α lam τ σ k f u₀ p₀) atTop
        (𝓝 (WithLp.toLp 2 (uStar, pStar))) ∧
      IsDiscreteSaddlePoint α lam k f uStar pStar ∧
      IsMinOn (discreteRestorationEnergy α lam k f) Set.univ uStar := by
  have hF_reg := regularity_discreteDataFidelityEReal hlam.le k f
  have hG_prop := isProperPotential_discreteSmoothedTV_ereal (N := N) α
  have hG_conv := convex_epigraph_discreteSmoothedTV_ereal (N := N) hα
  have hG_lsc := lowerSemicontinuous_discreteSmoothedTV_ereal (N := N) α
  have hstep_norm : τ * σ * ‖discreteGrad N‖ ^ 2 < 1 :=
    mul_opNorm_sq_discreteGrad_lt_one N hτ hσ hstep
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
      (fun w ↦ (discreteSmoothedTV α w : EReal)) = discreteSmoothedTVDual (N := N) α :=
    funext fun p ↦ fenchelConjugate_discreteSmoothedTV hα p
  have hΛ := nonempty_zeroSet_discreteKKT hα hlam k f
  rw [← hconj_eq] at hΛ
  obtain ⟨zStar, hzStar, hlim, _, _, _, _, _, _, hMin_ereal⟩ :=
    tendsto_chambollePockIter_saddle_and_min hF_reg.1 hF_reg.2.1 hF_reg.2.2
      hG_prop hG_conv hG_lsc hτ hσ hstep_norm hΛ (WithLp.toLp 2 (u₀, p₀))
  have hiter_eq : repairedPrimalDualIter α lam τ σ k f u₀ p₀ =
      chambollePockIter (discreteDataFidelityEReal lam k f)
        (TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
          (fun w ↦ (discreteSmoothedTV α w : EReal)))
        (discreteGrad N) τ σ (WithLp.toLp 2 (u₀, p₀)) := by
    ext n
    rw [repairedPrimalDualIter_def, chambollePockIter_def, hconj_eq]
    have hstep_fun : repairedPrimalDualStep α lam τ σ k f =
        chambollePockStep (discreteDataFidelityEReal lam k f) (discreteSmoothedTVDual α)
          (discreteGrad N) τ σ :=
      funext (repairedPrimalDualStep_eq_chambollePockStep hα hlam.le hτ hσ k f)
    rw [hstep_fun]
  rw [← hiter_eq] at hlim
  have hzStar_dual : zStar ∈ MonotoneOperator.zeroSet
      (chambollePockKKTOp (discreteDataFidelityEReal lam k f) (discreteSmoothedTVDual α)
        (discreteGrad N)) := by
    rwa [← hconj_eq]
  have hsaddle := isDiscreteSaddlePoint_of_mem_zeroSet_kkt α lam k f hzStar_dual
  have hMin : IsMinOn (discreteRestorationEnergy α lam k f) Set.univ zStar.ofLp.1 := by
    rw [isMinOn_univ_iff] at hMin_ereal ⊢
    intro u
    have hu := hMin_ereal u
    rw [discreteDataFidelityEReal_def, discreteDataFidelityEReal_def, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    simpa [discreteRestorationEnergy_def] using hu
  have hz_eta : WithLp.toLp 2 (zStar.ofLp.1, zStar.ofLp.2) = zStar := rfl
  exact ⟨zStar.ofLp.1, zStar.ofLp.2, hz_eta.symm ▸ hlim, hsaddle, hMin⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness and Compiled-Source Counterexamples -/

private lemma periodicNext_fin2_zero : periodicNext (0 : Fin 2) = 1 := by
  rw [periodicNext_def]; decide

private lemma periodicNext_fin2_one : periodicNext (1 : Fin 2) = 0 := by
  rw [periodicNext_def]; decide

/-- **Intended-domain non-vacuity witness on a $2 \times 2$ periodic grid (`N = 2`)**: for the
nontrivial periodic blur kernel $k = (\frac{3}{5}, \frac{1}{5}, \frac{1}{5}, 0)$ (not a multiple of
$\delta_0$), non-constant degraded image $f$ (`∇f ≠ 0`), $\alpha = 1/100 > 0$, $\lambda = 1 > 0$,
and step sizes $\tau = \sigma = 1/4$ ($\tau\sigma = 1/16 < 1/8$), all hypotheses of
`tendsto_repairedPrimalDual_saddle_and_min` hold jointly and yield convergence from
$(u^0, \mathbf{p}^0) = (f, \mathbf{0})$ to the unique global minimizer and saddle point. -/
theorem repairedPrimalDual_nonvacuity_witness :
    let k : Grid2D 2 → ℝ := fun q ↦
      if q = (0, 0) then 3 / 5 else if q = (0, 1) ∨ q = (1, 0) then 1 / 5 else 0
    let f : ImageSpace 2 := WithLp.toLp 2 fun q ↦ if q = (0, 0) then 1 else 0
    discreteGrad 2 f ≠ 0 ∧
      Function.Injective (bccbBlurCLM k) ∧
      ∃! uStar : ImageSpace 2,
        IsMinOn (discreteRestorationEnergy (1 / 100) 1 k f) Set.univ uStar ∧
        ∃ pStar : GradFieldSpace 2,
          Tendsto (repairedPrimalDualIter (1 / 100) 1 (1 / 4) (1 / 4) k f f 0) atTop
            (𝓝 (WithLp.toLp 2 (uStar, pStar))) ∧
          IsDiscreteSaddlePoint (1 / 100) 1 k f uStar pStar := by
  intro k f
  have hgrad_ne : discreteGrad 2 f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : GradFieldSpace 2 ↦ (p.ofLp (0, 0)).ofLp 0) h0
    simp only [discreteGrad_coord0, fwdDiffX_apply, periodicNext_fin2_zero] at hc
    norm_num [f] at hc
  have hinj : Function.Injective (bccbBlurCLM k) := by
    intro u v huv
    have hdiff : bccbBlurCLM k (u - v) = 0 := by rw [map_sub, huv, sub_self]
    let d := u - v
    have hq (i j : Fin 2) : (bccbBlurCLM k d).ofLp (i, j) = 0 := by rw [hdiff]; rfl
    have hsub00 : (0 : Fin 2) - 0 = 0 := by decide
    have hsub01 : (0 : Fin 2) - 1 = 1 := by decide
    have hsub10 : (1 : Fin 2) - 0 = 1 := by decide
    have hsub11 : (1 : Fin 2) - 1 = 0 := by decide
    have h00 := hq 0 0; have h01 := hq 0 1; have h10 := hq 1 0; have h11 := hq 1 1
    simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, hsub00, hsub01, hsub10, hsub11] at h00 h01 h10 h11
    norm_num [k] at h00 h01 h10 h11
    have hd00 : d.ofLp (0, 0) = 0 := by linarith
    have hd01 : d.ofLp (0, 1) = 0 := by linarith
    have hd10 : d.ofLp (1, 0) = 0 := by linarith
    have hd11 : d.ofLp (1, 1) = 0 := by linarith
    have hd0 : d = 0 := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact hd00
      · exact hd01
      · exact hd10
      · exact hd11
    exact sub_eq_zero.mp hd0
  obtain ⟨uStar, pStar, hlim, hsaddle, hmin⟩ :=
    tendsto_repairedPrimalDual_saddle_and_min (N := 2) (α := 1 / 100) (lam := 1)
      (τ := 1 / 4) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) k f f 0
  refine ⟨hgrad_ne, hinj, uStar, ⟨hmin, pStar, hlim, hsaddle⟩, fun u' ⟨hmin', _⟩ ↦ ?_⟩
  exact unique_minimizer_of_injective_blur (by norm_num) (by norm_num) hinj hmin' hmin

/-- **Counterexample to using the Euclidean $\|\cdot\|_X$ norm on pixelwise smoothed gradients**:
on the $2 \times 2$ periodic grid (`N = 2`) with $\alpha = 1$, at the non-constant image $u$ with
`u(0,0) = 1` and `0` elsewhere, the Euclidean $\ell_2$ expression
$\|\sqrt{1 + |\nabla u|^2}\|_X = 2\sqrt{2}$ strictly disagrees with the supremum over
$\mathbf{p} \in \mathcal{K}$ of the Euclidean-norm dual expression
$-\langle u, \mathrm{div}\,\mathbf{p}\rangle_X + \|\sqrt{1 - |\mathbf{p}|^2}\|_X$. -/
theorem literal_eq22_norm_ne_saddle_sup_counterexample :
    let u : ImageSpace 2 := WithLp.toLp 2 fun q ↦ if q = (0, 0) then 1 else 0
    let litReg : ℝ := ‖(WithLp.toLp 2 fun q : Grid2D 2 ↦
      Real.sqrt (1 + ‖(discreteGrad 2 u).ofLp q‖ ^ 2) : ImageSpace 2)‖
    let litDual (p : GradFieldSpace 2) : ℝ :=
      -⟪u, discreteDiv 2 p⟫_ℝ +
        ‖(WithLp.toLp 2 fun q : Grid2D 2 ↦
          Real.sqrt (1 * (1 - ‖p.ofLp q‖ ^ 2)) : ImageSpace 2)‖
    litReg = 2 * Real.sqrt 2 ∧
      litReg < sSup (litDual '' dualUnitBall 2) := by
  intro u litReg litDual
  have hgrad00 : ‖(discreteGrad 2 u).ofLp (0, 0)‖ ^ 2 = 2 := by
    rw [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply, periodicNext_fin2_zero]
    norm_num [u]
  have hgrad01 : ‖(discreteGrad 2 u).ofLp (0, 1)‖ ^ 2 = 1 := by
    rw [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply, periodicNext_fin2_zero,
      periodicNext_fin2_one]; norm_num [u]
  have hgrad10 : ‖(discreteGrad 2 u).ofLp (1, 0)‖ ^ 2 = 1 := by
    rw [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply, periodicNext_fin2_zero,
      periodicNext_fin2_one]; norm_num [u]
  have hgrad11 : ‖(discreteGrad 2 u).ofLp (1, 1)‖ ^ 2 = 0 := by
    rw [norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply, periodicNext_fin2_one]
    norm_num [u]
  have hlit_sq : litReg ^ 2 = 8 := by
    dsimp only [litReg]
    rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [hgrad00, hgrad01, hgrad10, hgrad11]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hlit_eq : litReg = 2 * Real.sqrt 2 := by
    have hnn : 0 ≤ litReg := norm_nonneg _
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  let p₀ : GradFieldSpace 2 := WithLp.toLp 2 fun q ↦ if q = (0, 0) then v₀ else 0
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hp₀_mem : p₀ ∈ dualUnitBall 2 := mem_dualUnitBall_iff.mpr fun q ↦ by
    by_cases hq : q = (0, 0)
    · subst hq
      have hsq : ‖p₀.ofLp (0, 0)‖ ^ 2 ≤ 1 ^ 2 := by simp [p₀, hv₀_sq]
      nlinarith [norm_nonneg (p₀.ofLp (0, 0))]
    · simp [p₀, hq]
  have hp₀_val : litDual p₀ = Real.sqrt 2 + Real.sqrt 3 := by
    dsimp only [litDual]
    rw [inner_discreteDiv_eq_neg_inner_discreteGrad, neg_neg, inner_gradFieldSpace_eq_sum,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hinner00 :
        ((discreteGrad 2 u).ofLp (0, 0)).ofLp 0 * (v₀.ofLp 0) +
          ((discreteGrad 2 u).ofLp (0, 0)).ofLp 1 * (v₀.ofLp 1) = Real.sqrt 2 := by
      simp only [discreteGrad_coord0, discreteGrad_coord1, fwdDiffX_apply, fwdDiffY_apply,
        periodicNext_fin2_zero, v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [u]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = (Real.sqrt 2 ^ 2) / Real.sqrt 2 := by
              rw [Real.sq_sqrt (by norm_num)]; ring
        _ = Real.sqrt 2 := by field_simp [h2ne]
    have hd_norm : ‖(WithLp.toLp 2 fun q : Grid2D 2 ↦
        Real.sqrt (1 * (1 - ‖p₀.ofLp q‖ ^ 2)) : ImageSpace 2)‖ = Real.sqrt 3 := by
      have hsq : ‖(WithLp.toLp 2 fun q : Grid2D 2 ↦
          Real.sqrt (1 * (1 - ‖p₀.ofLp q‖ ^ 2)) : ImageSpace 2)‖ ^ 2 = 3 := by
        rw [norm_sq_imageSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have hp00 : ‖p₀.ofLp (0, 0)‖ ^ 2 = 1 := hv₀_sq
        have hp01 : ‖p₀.ofLp (0, 1)‖ ^ 2 = 0 := by simp [p₀]
        have hp10 : ‖p₀.ofLp (1, 0)‖ ^ 2 = 0 := by simp [p₀]
        have hp11 : ‖p₀.ofLp (1, 1)‖ ^ 2 = 0 := by simp [p₀]
        simp only [hp00, hp01, hp10, hp11]; norm_num
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm |>.symm
    rw [hd_norm, show p₀.ofLp (0, 0) = v₀ from rfl, show p₀.ofLp (0, 1) = 0 by simp [p₀],
      show p₀.ofLp (1, 0) = 0 by simp [p₀], show p₀.ofLp (1, 1) = 0 by simp [p₀], hinner00]
    simp
  have hgt : 2 * Real.sqrt 2 < Real.sqrt 2 + Real.sqrt 3 := by
    have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hbdd : BddAbove (litDual '' dualUnitBall 2) := by
    refine (isCompact_dualUnitBall 2).bddAbove_image ?_
    have hcont1 : Continuous (fun p : GradFieldSpace 2 ↦ -⟪u, discreteDiv 2 p⟫_ℝ) :=
      (continuous_const.inner (discreteDiv 2).continuous).neg
    have hcont2 : Continuous (fun p : GradFieldSpace 2 ↦
        ‖(WithLp.toLp 2 fun q : Grid2D 2 ↦
          Real.sqrt (1 * (1 - ‖p.ofLp q‖ ^ 2)) : ImageSpace 2)‖) := by
      refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_))
      exact (continuous_const.mul
        (continuous_const.sub ((continuous_norm.comp (PiLp.continuous_apply 2 _ q)).pow 2))).sqrt
    exact (hcont1.add hcont2).continuousOn
  refine ⟨hlit_eq, ?_⟩
  rw [hlit_eq]
  exact hgt.trans_le (hp₀_val ▸ le_csSup hbdd ⟨p₀, hp₀_mem, rfl⟩)

/-- **Nonzero boundary normal-cone witness for $\partial \chi_{\mathcal{K}}(\mathbf{p})$**:
on the $2 \times 2$ periodic grid (`N = 2`), at the boundary dual field $\mathbf{p}$ with
$\mathbf{p}_{(0,0)} = (1, 0)$ and $\mathbf{p}_q = (0, 0)$ elsewhere ($\mathbf{p} \in \mathcal{K}$),
the outward normal vector $\mathbf{v}$ with $\mathbf{v}_{(0,0)} = (1, 0)$ is a nonzero element of
$\partial \chi_{\mathcal{K}}(\mathbf{p})$. -/
theorem subdifferential_charIndicator_dualUnitBall_nonzero_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p : GradFieldSpace 2 := WithLp.toLp 2 fun q ↦ if q = (0, 0) then e₀ else 0
    let v : GradFieldSpace 2 := WithLp.toLp 2 fun q ↦ if q = (0, 0) then e₀ else 0
    p ∈ dualUnitBall 2 ∧ v ≠ 0 ∧
      v ∈ TauCeti.subdifferential (innerₗ (GradFieldSpace 2))
        (charIndicator (dualUnitBall 2)) p := by
  intro e₀ p v
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [e₀]
  have hp_mem : p ∈ dualUnitBall 2 := mem_dualUnitBall_iff.mpr fun q ↦ by
    by_cases hq : q = (0, 0)
    · simp [p, hq, he₀_norm]
    · simp [p, hq]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : GradFieldSpace 2 ↦ (w.ofLp (0, 0)).ofLp 0) h0
    norm_num [v, e₀] at hc
  refine ⟨hp_mem, hv_ne, ?_⟩
  rw [mem_subdifferential_charIndicator_iff]
  refine ⟨hp_mem, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, inner_gradFieldSpace_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hv01 : v.ofLp (0, 1) = 0 := by simp [v]
  have hv10 : v.ofLp (1, 0) = 0 := by simp [v]
  have hv11 : v.ofLp (1, 1) = 0 := by simp [v]
  have hv00 : v.ofLp (0, 0) = e₀ := rfl
  have hp00 : p.ofLp (0, 0) = e₀ := rfl
  rw [hv00, hv01, hv10, hv11, PiLp.sub_apply, hp00]
  simp only [PiLp.zero_apply, mul_zero, add_zero, PiLp.sub_apply, e₀, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  have hz00 := mem_dualUnitBall_iff.mp hz (0, 0)
  have hsq : ((z.ofLp (0, 0)).ofLp 0) ^ 2 ≤ 1 ^ 2 := by
    have h1 : ‖z.ofLp (0, 0)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z.ofLp (0, 0))]
    rw [norm_sq_pixelGrad] at h1
    linarith [sq_nonneg ((z.ofLp (0, 0)).ofLp 1)]
  have habs := abs_le_of_sq_le_sq' hsq zero_le_one
  linarith

/-- Literal primal–dual step for Equation `(10)` (TeX label `26`) of Theorem 2.1 (TeX label `th21`),
combining `fftPrimalStep`, primal over-relaxation, and the projected-gradient dual formula
`paperDualStep`:
1. $u^{k+1} = \mathrm{fftPrimalStep}(\lambda, \tau, k, f, u^k, \mathbf{p}^k)$,
2. $\bar{u}^k = 2 u^{k+1} - u^k$,
3. $\mathbf{p}^{k+1} = \mathrm{paperDualStep}(\alpha, \sigma, \bar{u}^k, \mathbf{p}^k)$. -/
noncomputable def literalEq26Step {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) (z : WithLp 2 (ImageSpace N × GradFieldSpace N)) :
    WithLp 2 (ImageSpace N × GradFieldSpace N) :=
  let uNext := fftPrimalStep lam τ k f z.ofLp.1 z.ofLp.2
  let uBar := (2 : ℝ) • uNext - z.ofLp.1
  let pNext := paperDualStep α σ uBar z.ofLp.2
  WithLp.toLp 2 (uNext, pNext)

/-- Definitional formula for `Papers.arxiv_1605_09113.literalEq26Step`. -/
theorem literalEq26Step_def {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) (z : WithLp 2 (ImageSpace N × GradFieldSpace N)) :
    literalEq26Step α lam τ σ k f z =
      let uNext := fftPrimalStep lam τ k f z.ofLp.1 z.ofLp.2
      let uBar := (2 : ℝ) • uNext - z.ofLp.1
      let pNext := paperDualStep α σ uBar z.ofLp.2
      WithLp.toLp 2 (uNext, pNext) := by rfl

/-- Iterate sequence generated by `literalEq26Step`. -/
noncomputable def literalEq26Iter {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    WithLp 2 (ImageSpace N × GradFieldSpace N) :=
  (literalEq26Step α lam τ σ k f)^[n] (WithLp.toLp 2 (u₀, p₀))

/-- Definitional formula for `Papers.arxiv_1605_09113.literalEq26Iter`. -/
theorem literalEq26Iter_def {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    literalEq26Iter α lam τ σ k f u₀ p₀ n =
      (literalEq26Step α lam τ σ k f)^[n] (WithLp.toLp 2 (u₀, p₀)) := by rfl

@[simp, grind =]
theorem literalEq26Iter_zero {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) :
    literalEq26Iter α lam τ σ k f u₀ p₀ 0 = WithLp.toLp 2 (u₀, p₀) := by rfl

@[simp, grind =]
theorem literalEq26Iter_succ {N : ℕ} (α lam τ σ : ℝ) (k : Grid2D N → ℝ)
    (f u₀ : ImageSpace N) (p₀ : GradFieldSpace N) (n : ℕ) :
    literalEq26Iter α lam τ σ k f u₀ p₀ (n + 1) =
      literalEq26Step α lam τ σ k f (literalEq26Iter α lam τ σ k f u₀ p₀ n) :=
  Function.iterate_succ_apply' _ n _

private lemma bccbBlurCLM_delta0 (v : ImageSpace 2) :
    bccbBlurCLM (fun q : Grid2D 2 ↦ if q = (0, 0) then (1 : ℝ) else 0) v = v := by
  ext ⟨i, j⟩
  have hsub01 : (0 : Fin 2) - 1 = 1 := by decide
  have hsub10 : (1 : Fin 2) - 0 = 1 := by decide
  simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hsub01, hsub10]

/-- **Oscillation counterexample for the literal Equation `(10)` (TeX label `26`) in Theorem 2.1
(TeX label `th21`) using the projected-gradient dual update `paperDualStep`**: on the
$2 \times 2$ periodic grid (`N = 2`) with $\alpha = 1 > 0$, $\lambda = 1 > 0$, identity kernel
$K_k = I$ (`k = δ_{(0,0)}`), step sizes $\tau = 1/40 > 0$ and $\sigma = 4 > 0$ satisfying
$\tau\sigma = 1/10 < 1/8$, non-constant image $f$ (`f(0,j) = 1`, `f(1,j) = 0`), and
initialization $u^0 = f, \mathbf{p}^0 = \mathbf{0}$:
- at step 1, $\mathbf{p}^1_{(0,0)}$ hits the boundary sphere $\|\mathbf{p}^1_{(0,0)}\|_2 = 1$,
- at every step $n \ge 1$, the factor $\sqrt{1 - \|\mathbf{p}^n_{(0,0)}\|_2^2}$ vanishes while
  $1 - \sigma\sqrt{\alpha} = -3 < -1$, causing $\mathbf{p}^{n+1}_{(0,0)} = -\mathbf{p}^n_{(0,0)}$
  to flip sign at every step (`‖p^{n+1} - p^n‖ ≥ 2`), so `literalEq26Iter` does not converge. -/
theorem literal_eq26_oscillation_counterexample :
    let k : Grid2D 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    let f : ImageSpace 2 := WithLp.toLp 2 fun q ↦ if q.1 = 0 then 1 else 0
    let τ : ℝ := 1 / 40
    let σ : ℝ := 4
    0 < τ ∧ 0 < σ ∧ τ * σ < 1 / 8 ∧
      (∀ n ≥ 1,
        ((literalEq26Iter 1 1 τ σ k f f 0 (n + 1)).ofLp.2).ofLp (0, 0) =
          -((literalEq26Iter 1 1 τ σ k f f 0 n).ofLp.2).ofLp (0, 0) ∧
        ‖((literalEq26Iter 1 1 τ σ k f f 0 n).ofLp.2).ofLp (0, 0)‖ = 1) ∧
      ¬ ∃ zStar : WithLp 2 (ImageSpace 2 × GradFieldSpace 2),
        Tendsto (literalEq26Iter 1 1 τ σ k f f 0) atTop (𝓝 zStar) := by
  intro k f τ σ
  have hK_id : ∀ v : ImageSpace 2, bccbBlurCLM k v = v := bccbBlurCLM_delta0
  let eneg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have heneg_norm : ‖eneg‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [eneg]
  have hu1 : fftPrimalStep 1 τ k f f 0 = f := by
    obtain ⟨_, huniq⟩ := fftPrimalStep_solves_implicit_system (N := 2) (lam := 1) (τ := τ)
      (by norm_num) (by norm_num [τ]) k f f 0
    exact (huniq f (by simp [hK_id, sub_self])).symm
  have hp1 : ((literalEq26Iter 1 1 τ σ k f f 0 1).ofLp.2).ofLp (0, 0) = eneg := by
    rw [literalEq26Iter_succ, literalEq26Iter_zero, literalEq26Step_def]
    dsimp only [WithLp.ofLp_toLp]
    rw [hu1, show (2 : ℝ) • f - f = f by rw [two_smul, add_sub_cancel_right], paperDualStep_def]
    dsimp only [WithLp.ofLp_toLp]
    have hgrad_f : (discreteGrad 2 f).ofLp (0, 0) = eneg := by
      ext r
      fin_cases r
      · simp [discreteGrad_coord0, fwdDiffX_apply, periodicNext_fin2_zero, f, eneg]
      · simp [discreteGrad_coord1, fwdDiffY_apply, f, eneg]
    rw [hgrad_f]
    simp only [PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.sqrt_one, one_smul, smul_zero, zero_add]
    have hnorm4 : ‖σ • eneg‖ = 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num [σ] : (0 : ℝ) ≤ σ), heneg_norm, mul_one]
    rw [hnorm4, show max (1 : ℝ) 4 = 4 by norm_num]
    ext r; fin_cases r <;> norm_num [σ, eneg]
  have hflip_step (z : WithLp 2 (ImageSpace 2 × GradFieldSpace 2))
      (hunit : ‖z.ofLp.2.ofLp (0, 0)‖ = 1) :
      ((literalEq26Step 1 1 τ σ k f z).ofLp.2).ofLp (0, 0) = -(z.ofLp.2.ofLp (0, 0)) := by
    rw [literalEq26Step_def]
    dsimp only [WithLp.ofLp_toLp]
    rw [paperDualStep_def]
    dsimp only [WithLp.ofLp_toLp]
    set v := z.ofLp.2.ofLp (0, 0)
    have hsqrt0 : Real.sqrt (1 - ‖v‖ ^ 2) = 0 := by rw [hunit]; norm_num
    rw [hsqrt0, zero_smul, zero_sub, Real.sqrt_one, one_smul, smul_neg]
    have hstep_v : v + -(σ • v) = (-3 : ℝ) • v := by
      ext r; simp only [σ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hnorm3 : ‖(-3 : ℝ) • v‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, hunit]; norm_num
    rw [hstep_v, hnorm3, show max (1 : ℝ) 3 = 3 by norm_num]
    ext r; simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  let seq := literalEq26Iter 1 1 τ σ k f f 0
  have hseq_succ (n : ℕ) : seq (n + 1) = literalEq26Step 1 1 τ σ k f (seq n) :=
    literalEq26Iter_succ 1 1 τ σ k f f 0 n
  have hind : ∀ m : ℕ,
      ‖((seq (m + 1)).ofLp.2).ofLp (0, 0)‖ = 1 ∧
      ((seq (m + 2)).ofLp.2).ofLp (0, 0) = -((seq (m + 1)).ofLp.2).ofLp (0, 0) := by
    intro m
    induction m with
    | zero =>
      have h1 : ‖((seq 1).ofLp.2).ofLp (0, 0)‖ = 1 := by
        dsimp only [seq]; rw [hp1, heneg_norm]
      refine ⟨h1, ?_⟩
      change ((seq (1 + 1)).ofLp.2).ofLp (0, 0) = _
      rw [hseq_succ 1]
      exact hflip_step (seq 1) h1
    | succ m ih =>
      have hnorm_next : ‖((seq (m + 2)).ofLp.2).ofLp (0, 0)‖ = 1 := by
        rw [ih.2, norm_neg, ih.1]
      refine ⟨hnorm_next, ?_⟩
      change ((seq ((m + 2) + 1)).ofLp.2).ofLp (0, 0) = _
      rw [hseq_succ (m + 2)]
      exact hflip_step (seq (m + 2)) hnorm_next
  have hmain : ∀ n ≥ 1,
      ((seq (n + 1)).ofLp.2).ofLp (0, 0) = -((seq n).ofLp.2).ofLp (0, 0) ∧
      ‖((seq n).ofLp.2).ofLp (0, 0)‖ = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨(hind m).2, (hind m).1⟩
  refine ⟨by norm_num [τ], by norm_num [σ], by norm_num [τ, σ], hmain, ?_⟩
  rintro ⟨zStar, hlim⟩
  have hcomp : Continuous (fun z : WithLp 2 (ImageSpace 2 × GradFieldSpace 2) ↦
      (z.ofLp.2).ofLp (0, 0)) :=
    (PiLp.continuous_apply 2 _ (0, 0)).comp
      (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
  have hp_lim : Tendsto (fun n ↦ ((seq n).ofLp.2).ofLp (0, 0))
      atTop (𝓝 ((zStar.ofLp.2).ofLp (0, 0))) := (hcomp.tendsto zStar).comp hlim
  have hp_shift : Tendsto (fun n ↦ ((seq (n + 1)).ofLp.2).ofLp (0, 0))
      atTop (𝓝 ((zStar.ofLp.2).ofLp (0, 0))) := (tendsto_add_atTop_iff_nat 1).mpr hp_lim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp_lim (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hp_shift (1 / 2) (by norm_num)
  let n := max (max N₁ N₂) 1
  have hd1 := hN₁ n ((le_max_left N₁ N₂).trans (le_max_left _ _))
  have hd2 := hN₂ n ((le_max_right N₁ N₂).trans (le_max_left _ _))
  obtain ⟨hflip_n, hnorm_n⟩ := hmain n (le_max_right _ _)
  have hdist2 : dist (((seq (n + 1)).ofLp.2).ofLp (0, 0))
      (((seq n).ofLp.2).ofLp (0, 0)) = 2 := by
    rw [hflip_n, dist_eq_norm, show -((seq n).ofLp.2).ofLp (0, 0) -
        ((seq n).ofLp.2).ofLp (0, 0) = (-2 : ℝ) • ((seq n).ofLp.2).ofLp (0, 0) by module,
      norm_smul, Real.norm_eq_abs, hnorm_n]
    norm_num
  linarith [dist_triangle_right (((seq (n + 1)).ofLp.2).ofLp (0, 0))
    (((seq n).ofLp.2).ofLp (0, 0)) ((zStar.ofLp.2).ofLp (0, 0))]

/-- **Counterexample to holding $\overline{\mathbf{p}}^k \equiv \mathbf{0}$ fixed in the primal
step**: if $\overline{\mathbf{p}}^k = \mathbf{0}$ is held identically zero in `fftPrimalStep` for
`K = I`, $\lambda = 1$, $\alpha = 1$, $\tau = 1/10$, and a non-constant image $f$ on $N = 2$, then
$u^k = f$ for every $k \in \mathbb{N}$, which is not a global minimizer of
`discreteRestorationEnergy`. -/
theorem literal_zero_dual_bar_not_minimizer_counterexample :
    let k : Grid2D 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    let f : ImageSpace 2 := WithLp.toLp 2 fun q ↦ if q.1 = 0 then 1 else 0
    (∀ n : ℕ, (fun u ↦ fftPrimalStep 1 (1 / 10) k f u 0)^[n] f = f) ∧
      ¬ IsMinOn (discreteRestorationEnergy 1 1 k f) Set.univ f := by
  intro k f
  have hK_id : ∀ v : ImageSpace 2, bccbBlurCLM k v = v := bccbBlurCLM_delta0
  have hstep_fix : fftPrimalStep 1 (1 / 10) k f f 0 = f := by
    obtain ⟨_, huniq⟩ := fftPrimalStep_solves_implicit_system (N := 2) (lam := 1) (τ := 1 / 10)
      (by norm_num) (by norm_num) k f f 0
    exact (huniq f (by simp [hK_id, sub_self])).symm
  have hiter : ∀ n : ℕ, (fun u ↦ fftPrimalStep 1 (1 / 10) k f u 0)^[n] f = f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep_fix]
  refine ⟨hiter, ?_⟩
  intro hmin
  let c : ImageSpace 2 := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hle := isMinOn_univ_iff.mp hmin c
  have hEf : discreteRestorationEnergy 1 1 k f f = 4 * Real.sqrt 2 := by
    rw [discreteRestorationEnergy_def, discreteDataFidelity_def, hK_id, sub_self, norm_zero,
      show (1 / 2 : ℝ) * 0 ^ 2 = 0 by norm_num, zero_add,
      discreteSmoothedTV_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hg0 (j : Fin 2) : smoothedNorm 1 ((discreteGrad 2 f).ofLp (0, j)) = Real.sqrt 2 := by
      rw [smoothedNorm_def, norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply,
        periodicNext_fin2_zero]
      fin_cases j <;> norm_num [f]
    have hg1 (j : Fin 2) : smoothedNorm 1 ((discreteGrad 2 f).ofLp (1, j)) = Real.sqrt 2 := by
      rw [smoothedNorm_def, norm_sq_discreteGrad_pixel, fwdDiffX_apply, fwdDiffY_apply,
        periodicNext_fin2_one]
      fin_cases j <;> norm_num [f]
    rw [hg0 0, hg0 1, hg1 0, hg1 1]
    ring
  have hEc : discreteRestorationEnergy 1 1 k f c = 9 / 2 := by
    rw [discreteRestorationEnergy_def, discreteDataFidelity_def, hK_id, norm_sq_imageSpace_eq_sum,
      discreteSmoothedTV_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hgc : discreteGrad 2 c = 0 :=
      (discreteGrad_eq_zero_iff_const c).mpr fun _ _ ↦ rfl
    rw [hgc, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [f, c, smoothedNorm_def]
  rw [hEf, hEc] at hle
  have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_1605_09113
