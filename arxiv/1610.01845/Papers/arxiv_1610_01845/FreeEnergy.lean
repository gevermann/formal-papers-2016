module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.FreeEnergyBasic
public import Papers.arxiv_1610_01845.FreeEnergyStrip
public import Papers.arxiv_1610_01845.FreeEnergyBochner

/-!
# Free Energy, Analyticity, Complex Strip, Gibbs Phases, and Bochner Variance Bounds

Facade module re-exporting the single-cell generating sums, free-energy landscape, analyticity,
upper bounds, global maxima, critical points, single-cell and infinite-product Gibbs phases
(`FreeEnergyBasic`), the uniform zero-free and positive-real-part complex strip
(`FreeEnergyStrip`), and the discrete Bochner log-concave variance bounds (`FreeEnergyBochner`) for
Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a Curie-Weiss system
with binary interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Free energy, analyticity, bounds, critical points, and Gibbs phases**:
  re-exported from `Papers.arxiv_1610_01845.FreeEnergyBasic`.
- **Uniform complex strip**:
  `Papers.arxiv_1610_01845.exists_pos_strip_cellMomentSumC_ne_zero_and_re_phi₂C_pos`,
  re-exported from `Papers.arxiv_1610_01845.FreeEnergyStrip`.
- **Discrete Bochner log-concave variance bounds**:
  `Papers.arxiv_1610_01845.phi₂_le_inv_two_one_sub_exp`,
  `Papers.arxiv_1610_01845.phi₂_le_inv_add_half`,
  re-exported from `Papers.arxiv_1610_01845.FreeEnergyBochner`.

## Source correspondence

- `Dobush_cor.tex`:
  - Eqs. `(2.14)`–`(2.23)`, `(2.26)`, `(2.29)`–`(2.30)`, `(2.34)`, and Remarks 2.1 and 2.2.
-/

public section

namespace Papers.arxiv_1610_01845

/-- Combined critical-point and variance summary on `ℝ × (0, ∞) × ℝ`: for `1 < a, 0 < v, 0 < p`,
there exists a positive critical point `y > 0` solving `freeEnergyDeriv₁ a v y p μ = 0` whose
single-cell variance satisfies `0 < phi₂ a v (y + μ) p ≤ 1 / (a * p) + 1 / 2`. -/
theorem exists_crit_pos_and_phi₂_bounds {a v p : ℝ} (ha : 1 < a) (hv : 0 < v) (hp : 0 < p)
    (μ : ℝ) :
    ∃ y : ℝ, 0 < y ∧ freeEnergyDeriv₁ a v y p μ = 0 ∧
      0 < phi₂ a v (y + μ) p ∧ phi₂ a v (y + μ) p ≤ 1 / (a * p) + 1 / 2 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨y, hy⟩ := exists_freeEnergyDeriv₁_eq_zero ha hv.le hp μ
  exact ⟨y, pos_of_freeEnergyDeriv₁_eq_zero ha0 hv hp hy, hy,
    pos_phi₂ ha0 hv hp (y + μ), phi₂_le_inv_add_half ha0 hv hp (y + μ)⟩

end Papers.arxiv_1610_01845
