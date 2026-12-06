module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın, "Chebyshev
   polynomial coefficient bounds for a subclass of bi-univalent functions", arXiv:1605.08224v2,
   https://arxiv.org/abs/1605.08224. Original paper copyright (c) 2016-2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1605_08224.CoefficientBounds

/-!
# Fekete–Szegő Inequalities for the Chebyshev Bi-Mocanu Function Class

This module formalizes the Fekete–Szegő auxiliary weight $h(\mu)$, Schwarz-map Fekete–Szegő
representations, the piecewise Fekete–Szegő inequalities for $|a_3 - \mu a_2^2|$ on the Chebyshev
bi-Mocanu class $H_\Sigma(\lambda, t)$ (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu`), the
$\mu = 1$ corollary $|a_3 - a_2^2| \le t / (1 + 2\lambda)$, unconditional specializations and
first-order bounds, and resonant/non-resonant parameter witnesses from Section 3 of Şahsene
Altınkaya and Sibel Yalçın, *Chebyshev polynomial coefficient bounds for a subclass of bi-univalent
functions* (`arXiv:1605.08224v2`).

## Main declarations

- **Fekete–Szegő auxiliary scalar $h(\mu)$**:
  - `Papers.arxiv_1605_08224.chebyshevFeketeWeight`,
    `Papers.arxiv_1605_08224.chebyshevFeketeWeight_def`,
    `Papers.arxiv_1605_08224.chebyshevFeketeWeight_apply`,
    `Papers.arxiv_1605_08224.chebyshevFeketeWeight_one`: the auxiliary weight
    $h(\mu) = U_1^2(t)(1 - \mu) / (2((1 + \lambda) U_1^2(t) - U_2(t)(1 + \lambda)^2))$.
  - `Papers.arxiv_1605_08224.chebyshevFeketeDenom_eq`,
    `Papers.arxiv_1605_08224.chebyshevFeketeWeight_eq_div`,
    `Papers.arxiv_1605_08224.abs_chebyshevFeketeWeight_le_iff`,
    `Papers.arxiv_1605_08224.abs_chebyshevFeketeWeight_ge_iff`: expanded polynomial denominator
    identity, rational form of $h(\mu)$, and threshold equivalences comparing $|h(\mu)|$ with
    $1 / (4(1 + 2\lambda))$.
- **Fekete–Szegő identities and bounds on $H_\Sigma(\lambda, t)$**:
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le`:
    unconditional bound $\|a_3 - a_2^2\| \le t / (1 + 2\lambda)$ across all $\lambda \ge 0$ and
    $t \in (\sqrt{2}/2, 1]$.
  - `IsChebyshevBiMocanu.exists_isSchwarzMap_feketeSzego_eq`,
    `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_le`,
    `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_ge`:
    Schwarz-map representations of $a_3 - \mu a_2^2$ and bounds in terms of $|h(\mu)|$
    (all in `namespace Papers.arxiv_1605_08224`).
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_ge`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_max`: unconditional
    first-branch bound, unconditional cleared-denominator second-branch bound, and non-resonant
    quotient/piecewise/max Fekete–Szegő inequalities.
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_zero`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_one_le`: unconditional
    complex-parameter bound
    $\|a_3 - \mu a_2^2\| \le t / (1 + 2\lambda) + 4\|1 - \mu\| t^2 / (1 + \lambda)^2$ and
    unconditional specializations at $\lambda = 0$ and $\lambda \ge 1$.
- **Resonant and non-resonant parameter witnesses**:
  - `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_feketeSzego`,
    `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_one_third_one`,
    `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_joint_nonresonant_witness`.

## Source correspondence

In `__ahsene-Chebyshev-Tamsui.tex` (Section 3, lines 381–450):

- Auxiliary weight $h(\mu)$ (lines 425–429): `chebyshevFeketeWeight`,
  `chebyshevFeketeWeight_def`, `chebyshevFeketeWeight_apply`, `chebyshevFeketeWeight_one`,
  `chebyshevFeketeDenom_eq`, `chebyshevFeketeWeight_eq_div`, `abs_chebyshevFeketeWeight_le_iff`,
  `abs_chebyshevFeketeWeight_ge_iff`.
- Proof identities for $a_3 - \mu a_2^2$ and $|h(\mu)|$ regime bounds (lines 411–440):
  `IsChebyshevBiMocanu.exists_isSchwarzMap_feketeSzego_eq`,
  `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_le`,
  `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_ge`.
- Section 3 Theorem 3 piecewise Fekete–Szegő inequality (lines 384–408):
  `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le`,
  `IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge`,
  `IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_ge`,
  `IsChebyshevBiMocanu.norm_feketeSzego_le`, `IsChebyshevBiMocanu.norm_feketeSzego_le_max`,
  together with unconditional `IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq`,
  `IsChebyshevBiMocanu.norm_feketeSzego_le_zero`, and
  `IsChebyshevBiMocanu.norm_feketeSzego_le_of_one_le`.
- Section 3 Corollary 4 at $\mu = 1$ (lines 441–448):
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le`.

## Formalization notes

- **Vanishing denominator along $4(1 + \lambda) t^2 - (1 + \lambda)^2(4 t^2 - 1) = 0$ in Theorem 3's
  second branch and $h(\mu)$ (`arXiv:1605.08224v2`, Section 3, lines 400–405 and 414–428)**: For
  every $t \in (\sqrt{2}/2, 1]$, the parameter $\lambda = 1 / (4 t^2 - 1) \in [1/3, 1)$ satisfies
  the standing assumptions $\lambda \ge 0$ and $t \in (\sqrt{2}/2, 1]$ of Definition 1, while
  $4(1 + \lambda) t^2 - (1 + \lambda)^2(4 t^2 - 1) = (1 + \lambda)^2 - 4(\lambda + \lambda^2) t^2 =
  0$. Along this locus, the branch threshold
  $\frac{1}{8(1 + 2\lambda)}\left|\frac{(1 + \lambda)^2}{t^2} - 4\lambda(1 + \lambda)\right|$
  vanishes, placing every $\mu \neq 1$ strictly in the second branch of Theorem 3 where the
  denominators of $h(\mu)$ and
  $\frac{8|1 - \mu| t^3}{|4(1 + \lambda) t^2 - (1 + \lambda)^2(4 t^2 - 1)|}$ vanish even though
  $H_\Sigma(\lambda, t)$ contains the Möbius map $z \mapsto z / (1 - \frac{1}{8} z)$ with
  $a_3 - \mu a_2^2 = (1 - \mu) / 64 \neq 0$ (`exists_isChebyshevBiMocanu_resonant_feketeSzego`,
  `exists_isChebyshevBiMocanu_one_third_one`). Corollary 4
  (`IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le`), the first branch of Theorem 3
  (`IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le`, where the branch hypothesis forces
  $\mu = 1$ on the resonant locus), the cleared-denominator form of the second branch
  (`IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge`), and the first-order bound
  (`IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq`) hold unconditionally, whereas the divided
  second-branch and combined bounds include the explicit nonvanishing hypothesis
  $4(1 + \lambda) t^2 - (1 + \lambda)^2(4 t^2 - 1) \neq 0$ (discharged automatically at
  $\lambda = 0$ and for $\lambda \ge 1$). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1605_08224

open Complex

/-! ### Fekete–Szegő Auxiliary Scalar $h(\mu)$ -/

section ChebyshevFeketeWeight

/-- Auxiliary real weight $h(\mu) = U_1^2(t)(1 - \mu) / (2((1 + \lambda) U_1^2(t) -
U_2(t)(1 + \lambda)^2))$ governing the Fekete–Szegő threshold for $H_\Sigma(\lambda, t)$. -/
@[expose] noncomputable def chebyshevFeketeWeight (lam t μ : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 * (1 - μ) /
    (2 * ((1 + lam) * (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 -
      (Polynomial.Chebyshev.U ℝ 2).eval t * (1 + lam) ^ 2))

/-- Function-level unfolding of `chebyshevFeketeWeight`. -/
theorem chebyshevFeketeWeight_def (lam t : ℝ) :
    chebyshevFeketeWeight lam t = fun μ : ℝ ↦
      (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 * (1 - μ) /
        (2 * ((1 + lam) * (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 -
          (Polynomial.Chebyshev.U ℝ 2).eval t * (1 + lam) ^ 2)) := rfl

/-- Pointwise evaluation formula for `chebyshevFeketeWeight`. -/
theorem chebyshevFeketeWeight_apply (lam t μ : ℝ) :
    chebyshevFeketeWeight lam t μ =
      (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 * (1 - μ) /
        (2 * ((1 + lam) * (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 -
          (Polynomial.Chebyshev.U ℝ 2).eval t * (1 + lam) ^ 2)) := rfl

/-- At `μ = 1`, `chebyshevFeketeWeight lam t 1 = 0` for all `lam, t : ℝ`. -/
theorem chebyshevFeketeWeight_one (lam t : ℝ) : chebyshevFeketeWeight lam t 1 = 0 := by
  simp [chebyshevFeketeWeight_apply]

/-- Algebraic identity equating the two polynomial forms of the Chebyshev Fekete–Szegő denominator:
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) =
(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2`. -/
theorem chebyshevFeketeDenom_eq (lam t : ℝ) :
    4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) =
      (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 := by
  ring

/-- Explicit rational formula for `chebyshevFeketeWeight` after evaluating $U_1(t) = 2t$
and $U_2(t) = 4t^2 - 1$:
`chebyshevFeketeWeight lam t μ =
2 * t ^ 2 * (1 - μ) / (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1))`. -/
theorem chebyshevFeketeWeight_eq_div (lam t μ : ℝ) :
    chebyshevFeketeWeight lam t μ =
      2 * t ^ 2 * (1 - μ) / (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)) := by
  rw [chebyshevFeketeWeight_apply, Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one]
  rw [show (2 * t) ^ 2 * (1 - μ) = 2 * (2 * t ^ 2 * (1 - μ)) by ring,
    show 2 * ((1 + lam) * (2 * t) ^ 2 - (4 * t ^ 2 - 1) * (1 + lam) ^ 2) =
      2 * (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

private lemma abs_chebyshevFeketeThreshold_eq {lam t : ℝ} (ht : 0 < t) :
    |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| =
      |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| / t ^ 2 := by
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
  have hsub : (1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam) =
      (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)) / t ^ 2 := by
    rw [chebyshevFeketeDenom_eq]
    field_simp [ht2_pos.ne']
  rw [hsub, abs_div, abs_of_pos ht2_pos]

private lemma abs_chebyshevFeketeWeight_eq {lam t μ : ℝ} (ht : 0 < t) :
    |chebyshevFeketeWeight lam t μ| =
      2 * t ^ 2 * |μ - 1| / |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| := by
  have ht2_pos : 0 < 2 * t ^ 2 := by positivity
  rw [chebyshevFeketeWeight_eq_div, abs_div, abs_mul, abs_of_pos ht2_pos, abs_sub_comm]

/-- Sub-threshold equivalence for `|chebyshevFeketeWeight lam t μ|`: for `0 ≤ lam`, `0 < t`, and
nonvanishing denominator `4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0`,
`|chebyshevFeketeWeight lam t μ| ≤ 1 / (4 * (1 + 2 * lam))` holds if and only if
`|μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)|`. -/
theorem abs_chebyshevFeketeWeight_le_iff {lam t μ : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    |chebyshevFeketeWeight lam t μ| ≤ 1 / (4 * (1 + 2 * lam)) ↔
      |μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| := by
  have hden_pos : 0 < |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| :=
    abs_pos.mpr hden
  have h2t2_pos : 0 < 2 * t ^ 2 := by positivity
  have h12lam_pos : 0 < 1 + 2 * lam := by linarith
  rw [abs_chebyshevFeketeWeight_eq ht, abs_chebyshevFeketeThreshold_eq ht, div_le_iff₀ hden_pos,
    ← le_div_iff₀' h2t2_pos]
  refine Iff.of_eq (congrArg (|μ - 1| ≤ ·) ?_)
  field_simp [h12lam_pos.ne', ht.ne']
  ring

/-- Super-threshold equivalence for `|chebyshevFeketeWeight lam t μ|`: for `0 ≤ lam`, `0 < t`, and
nonvanishing denominator `4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0`,
`1 / (4 * (1 + 2 * lam)) ≤ |chebyshevFeketeWeight lam t μ|` holds if and only if
`1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1|`. -/
theorem abs_chebyshevFeketeWeight_ge_iff {lam t μ : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    1 / (4 * (1 + 2 * lam)) ≤ |chebyshevFeketeWeight lam t μ| ↔
      1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1| := by
  have hden_pos : 0 < |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| :=
    abs_pos.mpr hden
  have h2t2_pos : 0 < 2 * t ^ 2 := by positivity
  have h12lam_pos : 0 < 1 + 2 * lam := by linarith
  rw [abs_chebyshevFeketeWeight_eq ht, abs_chebyshevFeketeThreshold_eq ht, le_div_iff₀ hden_pos,
    ← div_le_iff₀' h2t2_pos]
  refine Iff.of_eq (congrArg (· ≤ |μ - 1|) ?_)
  field_simp [h12lam_pos.ne', ht.ne']
  ring

end ChebyshevFeketeWeight

/-! ### Unconditional $\mu = 1$ Fekete–Szegő Bound -/

section MuEqOne

/-- **Corollary 4** (`__ahsene-Chebyshev-Tamsui.tex:443-448`), unconditional Fekete–Szegő
inequality at `μ = 1` for `f ∈ H_Σ(lam, t)`: `‖a₃ - a₂ ^ 2‖ ≤ t / (1 + 2 * lam)`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ t / (1 + 2 * lam) := by
  obtain ⟨ω, ν, hω, hν, -, -, -, -, -, -, heq18_simp, -⟩ := hf.exists_isSchwarzMap_derived
  have ht_pos : 0 < t := hf.pos_right
  have hlam : 0 ≤ lam := hf.nonneg
  have h12lam_pos : 0 < 1 + 2 * lam := by linarith
  have hU1 : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) = 2 * (t : ℂ) := by
    rw [Polynomial.Chebyshev.U_one]
    simp
  have hcoef : ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ)))‖ =
      t / (2 * (1 + 2 * lam)) := by
    rw [hU1, show 4 * (1 + 2 * (lam : ℂ)) = ((4 * (1 + 2 * lam) : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [h12lam_pos.ne']
    ring
  have hdiff : ‖taylorCoeffZero ω 2 - taylorCoeffZero ν 2‖ ≤ 2 :=
    (norm_sub_le _ _).trans
      (by linarith [hω.norm_taylorCoeffZero_le_one 2, hν.norm_taylorCoeffZero_le_one 2])
  rw [heq18_simp, norm_mul, hcoef]
  calc t / (2 * (1 + 2 * lam)) * ‖taylorCoeffZero ω 2 - taylorCoeffZero ν 2‖
      ≤ t / (2 * (1 + 2 * lam)) * 2 := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = t / (1 + 2 * lam) := by
        field_simp [h12lam_pos.ne']

end MuEqOne

/-! ### Schwarz-Map Fekete–Szegő Representations and $|h(\mu)|$ Regime Bounds -/

section SchwarzFeketeSzego

/-- Schwarz-map Fekete–Szegő representations of `a₃ - μ * a₂ ^ 2` for `f ∈ H_Σ(lam, t)` away from
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0`, expressing `a₃ - μ * a₂ ^ 2` both
in rational Chebyshev form and in linear combination of `c₂` and `d₂` weighted by
`chebyshevFeketeWeight lam t μ ± 1 / (4 * (1 + 2 * lam))`. -/
theorem IsChebyshevBiMocanu.exists_isSchwarzMap_feketeSzego_eq {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (μ : ℝ)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    ∃ ω ν : ℂ → ℂ, IsSchwarzMap ω ∧ IsSchwarzMap ν ∧
      taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
        (1 - (μ : ℂ)) *
            ((((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 3 *
              (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) /
              (2 * (1 + (lam : ℂ)) * (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 -
                2 * (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) * (1 + (lam : ℂ)) ^ 2)) +
          (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
            (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) ∧
      taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
          (((chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
              taylorCoeffZero ω 2 +
            ((chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
              taylorCoeffZero ν 2) := by
  obtain ⟨ω, ν, hω, hν, -, -, -, -, heq17_poly, -, heq18_simp, -⟩ :=
    hf.exists_isSchwarzMap_derived
  have hlam : 0 ≤ lam := hf.nonneg
  have hU1_r : (Polynomial.Chebyshev.U ℝ 1).eval t = 2 * t := by
    rw [Polynomial.Chebyshev.U_one]
    simp
  have hU2_r : (Polynomial.Chebyshev.U ℝ 2).eval t = 4 * t ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.U_two]
    simp
  let D : ℂ := 2 * (1 + (lam : ℂ)) * (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 -
    2 * (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) * (1 + (lam : ℂ)) ^ 2
  have hD_eq : D = ((2 * (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)) : ℝ) : ℂ) := by
    dsimp only [D]
    rw [hU1_r, hU2_r]
    push_cast
    ring
  have hD_ne : D ≠ 0 := by
    rw [hD_eq]
    exact ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hden)
  have ha2_mul : D * taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 3 *
        (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) := by
    have hD_alt : D = ((2 * ((1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2) : ℝ) : ℂ) := by
      rw [hD_eq, chebyshevFeketeDenom_eq]
    rw [hD_alt, hU1_r]
    push_cast at heq17_poly ⊢
    linear_combination 2 * heq17_poly
  have ha2_eq : taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 3 *
        (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) / D := by
    apply mul_left_cancel₀ hD_ne
    rw [ha2_mul]
    field_simp [hD_ne]
  have h12lam_c_ne : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    rw [show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have heq_first : taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
      (1 - (μ : ℂ)) *
          ((((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 3 *
            (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) / D) +
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
          (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) := by
    calc taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2
        = (1 - (μ : ℂ)) * taylorCoeffZero f 2 ^ 2 +
            (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by ring
      _ = _ := by rw [heq18_simp, ha2_eq]
  have heq_second : taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
        (((chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ω 2 +
          ((chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ν 2) := by
    have hwt_c : ((chebyshevFeketeWeight lam t μ : ℝ) : ℂ) =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 * (1 - (μ : ℂ)) / D := by
      rw [chebyshevFeketeWeight_apply]
      dsimp only [D]
      push_cast
      congr 1
      ring
    have h12_cast : ((1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) = 1 / (4 * (1 + 2 * (lam : ℂ))) := by
      push_cast
      rfl
    rw [heq_first, ofReal_add, ofReal_sub, hwt_c, h12_cast]
    field_simp [hD_ne, h12lam_c_ne]
    ring
  exact ⟨ω, ν, hω, hν, heq_first, heq_second⟩

private lemma norm_feketeSzego_le_two_mul_abs_add {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (μ : ℝ)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      2 * t * (|chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam))| +
        |chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam))|) := by
  obtain ⟨ω, ν, hω, hν, -, heq2⟩ := hf.exists_isSchwarzMap_feketeSzego_eq μ hden
  have ht_pos : 0 < t := hf.pos_right
  have hU1_norm : ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ)‖ = 2 * t := by
    rw [Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, ofReal_mul,
      ofReal_ofNat, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_real,
      Real.norm_of_nonneg ht_pos.le]
  rw [heq2, norm_mul, hU1_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖((chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ω 2 +
          ((chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ν 2‖
      ≤ ‖((chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ω 2‖ +
          ‖((chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam)) : ℝ) : ℂ) *
            taylorCoeffZero ν 2‖ := norm_add_le _ _
    _ = |chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam))| * ‖taylorCoeffZero ω 2‖ +
          |chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam))| * ‖taylorCoeffZero ν 2‖ := by
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam))| * 1 +
          |chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam))| * 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hω.norm_taylorCoeffZero_le_one 2) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hν.norm_taylorCoeffZero_le_one 2) (abs_nonneg _))
    _ = |chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam))| +
          |chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam))| := by ring

/-- Sub-threshold `|chebyshevFeketeWeight|` bound on `‖a₃ - μ * a₂ ^ 2‖` for `f ∈ H_Σ(lam, t)`:
when `|chebyshevFeketeWeight lam t μ| ≤ 1 / (4 * (1 + 2 * lam))` and
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0`,
`‖a₃ - μ * a₂ ^ 2‖ ≤ t / (1 + 2 * lam)`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_le
    {lam t : ℝ} {f : ℂ → ℂ} (hf : IsChebyshevBiMocanu lam t f) {μ : ℝ}
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0)
    (hμ : |chebyshevFeketeWeight lam t μ| ≤ 1 / (4 * (1 + 2 * lam))) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ t / (1 + 2 * lam) := by
  have h12lam_pos : 0 < 1 + 2 * lam := by linarith [hf.nonneg]
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hμ
  have habs1 : |chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam))| =
      chebyshevFeketeWeight lam t μ + 1 / (4 * (1 + 2 * lam)) :=
    abs_of_nonneg (by linarith)
  have habs2 : |chebyshevFeketeWeight lam t μ - 1 / (4 * (1 + 2 * lam))| =
      1 / (4 * (1 + 2 * lam)) - chebyshevFeketeWeight lam t μ := by
    rw [abs_of_nonpos (by linarith)]
    ring
  refine (norm_feketeSzego_le_two_mul_abs_add hf μ hden).trans_eq ?_
  rw [habs1, habs2]
  field_simp [h12lam_pos.ne']
  ring

/-- Super-threshold `|chebyshevFeketeWeight|` bound on `‖a₃ - μ * a₂ ^ 2‖` for `f ∈ H_Σ(lam, t)`:
when `1 / (4 * (1 + 2 * lam)) ≤ |chebyshevFeketeWeight lam t μ|` and
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0`,
`‖a₃ - μ * a₂ ^ 2‖ ≤ 4 * t * |chebyshevFeketeWeight lam t μ|`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_ge
    {lam t : ℝ} {f : ℂ → ℂ} (hf : IsChebyshevBiMocanu lam t f) {μ : ℝ}
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0)
    (hμ : 1 / (4 * (1 + 2 * lam)) ≤ |chebyshevFeketeWeight lam t μ|) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      4 * t * |chebyshevFeketeWeight lam t μ| := by
  have hc_pos : 0 < 1 / (4 * (1 + 2 * lam)) := by
    have h12lam_pos : 0 < 1 + 2 * lam := by linarith [hf.nonneg]
    positivity
  refine (norm_feketeSzego_le_two_mul_abs_add hf μ hden).trans_eq ?_
  rcases le_abs'.mp hμ with hneg | hpos
  · have habs_w : |chebyshevFeketeWeight lam t μ| = -chebyshevFeketeWeight lam t μ :=
      abs_of_nonpos (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), habs_w]
    ring
  · have habs_w : |chebyshevFeketeWeight lam t μ| = chebyshevFeketeWeight lam t μ :=
      abs_of_nonneg (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), habs_w]
    ring

end SchwarzFeketeSzego

/-! ### Piecewise, Cleared-Denominator, and Special-Case Fekete–Szegő Inequalities -/

section FeketeSzegoInequalities

/-- **Theorem 3** (`__ahsene-Chebyshev-Tamsui.tex:384-408`), unconditional first-branch
Fekete–Szegő inequality for `f ∈ H_Σ(lam, t)`: whenever
`|μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)|`, one has
`‖a₃ - μ * a₂ ^ 2‖ ≤ t / (1 + 2 * lam)` across all `lam ≥ 0` and `t ∈ (√2 / 2, 1]` (including the
resonant locus where the right-hand side of `hμ` vanishes and forces `μ = 1`). -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) {μ : ℝ}
    (hμ : |μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)|) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ t / (1 + 2 * lam) := by
  by_cases hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0
  · rw [abs_chebyshevFeketeThreshold_eq hf.pos_right, hden, abs_zero, zero_div, mul_zero] at hμ
    have hμ1 : μ = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hμ)
    subst hμ1
    simpa using hf.norm_taylorCoeffZero_three_sub_sq_le
  · exact hf.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_le hden
      ((abs_chebyshevFeketeWeight_le_iff hf.nonneg hf.pos_right hden).mpr hμ)

/-- **Theorem 3** (`__ahsene-Chebyshev-Tamsui.tex:384-408`), unconditional cleared-denominator
second-branch Fekete–Szegő inequality for `f ∈ H_Σ(lam, t)`: whenever
`1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1|`,
one has `|4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| * ‖a₃ - μ * a₂ ^ 2‖ ≤
8 * |1 - μ| * t ^ 3`. -/
theorem IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) {μ : ℝ}
    (hμ : 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1|) :
    |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| *
        ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      8 * |1 - μ| * t ^ 3 := by
  have ht_pos : 0 < t := hf.pos_right
  by_cases hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0
  · rw [hden, abs_zero, zero_mul]
    positivity
  · have hden_pos : 0 < |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| :=
      abs_pos.mpr hden
    have hw := hf.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_ge hden
      ((abs_chebyshevFeketeWeight_ge_iff hf.nonneg ht_pos hden).mpr hμ)
    rw [abs_chebyshevFeketeWeight_eq ht_pos, abs_sub_comm μ 1] at hw
    calc |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| *
            ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖
        ≤ |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| *
            (4 * t * (2 * t ^ 2 * |1 - μ| /
              |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)|)) :=
          mul_le_mul_of_nonneg_left hw hden_pos.le
      _ = 4 * t * (|4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| *
            (2 * t ^ 2 * |1 - μ| /
              |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)|)) := by ring
      _ = 8 * |1 - μ| * t ^ 3 := by
          rw [mul_div_cancel₀ _ hden_pos.ne']
          ring

/-- **Theorem 3** (`__ahsene-Chebyshev-Tamsui.tex:384-408`), divided second-branch Fekete–Szegő
inequality for `f ∈ H_Σ(lam, t)` away from
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0`: whenever
`1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1|`,
`‖a₃ - μ * a₂ ^ 2‖ ≤ 8 * |1 - μ| * t ^ 3 /
|4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)|`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_ge {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) {μ : ℝ}
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0)
    (hμ : 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| ≤ |μ - 1|) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      8 * |1 - μ| * t ^ 3 / |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| := by
  rw [le_div_iff₀ (abs_pos.mpr hden), mul_comm]
  exact hf.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge hμ

/-- **Theorem 3** (`__ahsene-Chebyshev-Tamsui.tex:384-408`), combined piecewise Fekete–Szegő
inequality for `f ∈ H_Σ(lam, t)` and `μ : ℝ` away from
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (μ : ℝ)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      if |μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| then
        t / (1 + 2 * lam)
      else
        8 * |1 - μ| * t ^ 3 / |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| := by
  split_ifs with hμ
  · exact hf.norm_feketeSzego_le_of_abs_sub_one_le hμ
  · exact hf.norm_feketeSzego_le_of_abs_sub_one_ge hden (le_of_not_ge hμ)

/-- **Theorem 3** (`__ahsene-Chebyshev-Tamsui.tex:384-408`), combined `max`-form Fekete–Szegő
inequality for `f ∈ H_Σ(lam, t)` and `μ : ℝ` away from
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_max {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (μ : ℝ)
    (hden : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) ≠ 0) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      max (t / (1 + 2 * lam))
        (8 * |1 - μ| * t ^ 3 / |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)|) := by
  have h := hf.norm_feketeSzego_le μ hden
  split_ifs at h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- Unconditional first-order complex-parameter Fekete–Szegő bound for `f ∈ H_Σ(lam, t)` and any
`μ : ℂ` (valid across all `lam ≥ 0` and `t ∈ (√2 / 2, 1]`, including the resonant locus):
`‖a₃ - μ * a₂ ^ 2‖ ≤ t / (1 + 2 * lam) + 4 * ‖1 - μ‖ * t ^ 2 / (1 + lam) ^ 2`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (μ : ℂ) :
    ‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖ ≤
      t / (1 + 2 * lam) + 4 * ‖1 - μ‖ * t ^ 2 / (1 + lam) ^ 2 := by
  have ha2_le := hf.norm_taylorCoeffZero_two_le_div_one_add
  have ha2_sq : ‖taylorCoeffZero f 2‖ ^ 2 ≤ 4 * t ^ 2 / (1 + lam) ^ 2 := by
    have hsq : ‖taylorCoeffZero f 2‖ ^ 2 ≤ (2 * t / (1 + lam)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha2_le 2
    exact hsq.trans_eq (by rw [div_pow]; ring)
  calc ‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖
      = ‖(taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) +
          (1 - μ) * taylorCoeffZero f 2 ^ 2‖ := by ring_nf
    _ ≤ ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ +
          ‖(1 - μ) * taylorCoeffZero f 2 ^ 2‖ := norm_add_le _ _
    _ = ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ +
          ‖1 - μ‖ * ‖taylorCoeffZero f 2‖ ^ 2 := by rw [norm_mul, norm_pow]
    _ ≤ t / (1 + 2 * lam) + ‖1 - μ‖ * (4 * t ^ 2 / (1 + lam) ^ 2) :=
        add_le_add hf.norm_taylorCoeffZero_three_sub_sq_le
          (mul_le_mul_of_nonneg_left ha2_sq (norm_nonneg _))
    _ = t / (1 + 2 * lam) + 4 * ‖1 - μ‖ * t ^ 2 / (1 + lam) ^ 2 := by ring

/-- Unconditional bi-starlike specialization (`lam = 0`) of the Chebyshev Fekete–Szegő inequality:
for `f ∈ H_Σ(0, t)` and `μ : ℝ`,
`‖a₃ - μ * a₂ ^ 2‖ ≤ if |μ - 1| ≤ 1 / (8 * t ^ 2) then t else 8 * |1 - μ| * t ^ 3`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_zero {t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu 0 t f) (μ : ℝ) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      if |μ - 1| ≤ 1 / (8 * t ^ 2) then t else 8 * |1 - μ| * t ^ 3 := by
  have ht_pos : 0 < t := hf.pos_right
  have hden_eq : 4 * (1 + (0 : ℝ)) * t ^ 2 - (1 + (0 : ℝ)) ^ 2 * (4 * t ^ 2 - 1) = 1 := by ring
  have hden : 4 * (1 + (0 : ℝ)) * t ^ 2 - (1 + (0 : ℝ)) ^ 2 * (4 * t ^ 2 - 1) ≠ 0 := by
    rw [hden_eq]
    exact one_ne_zero
  have hthresh : 1 / (8 * (1 + 2 * (0 : ℝ))) *
      |(1 + (0 : ℝ)) ^ 2 / t ^ 2 - 4 * (0 : ℝ) * (1 + (0 : ℝ))| = 1 / (8 * t ^ 2) := by
    have ht2_pos : 0 < 1 / t ^ 2 := by positivity
    rw [show (1 + (0 : ℝ)) ^ 2 / t ^ 2 - 4 * (0 : ℝ) * (1 + (0 : ℝ)) = 1 / t ^ 2 by ring,
      abs_of_pos ht2_pos]
    ring
  have h := hf.norm_feketeSzego_le μ hden
  rw [hthresh, hden_eq, abs_one, div_one,
    show t / (1 + 2 * (0 : ℝ)) = t by ring] at h
  exact h

/-- Unconditional specialization of the piecewise Chebyshev Fekete–Szegő inequality for `1 ≤ lam`
(including the bi-convex Chebyshev subclass `lam = 1`), where
`4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) < 0` for all `t ∈ (√2 / 2, 1]`. -/
theorem IsChebyshevBiMocanu.norm_feketeSzego_le_of_one_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (hlam1 : 1 ≤ lam) (μ : ℝ) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
      if |μ - 1| ≤ 1 / (8 * (1 + 2 * lam)) * |(1 + lam) ^ 2 / t ^ 2 - 4 * lam * (1 + lam)| then
        t / (1 + 2 * lam)
      else
        8 * |1 - μ| * t ^ 3 / |4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)| := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := hf.pos_right
  have ht_sq_gt : (1 / 2 : ℝ) < t ^ 2 := by
    have hsub : 0 < (t - Real.sqrt 2 / 2) * (t + Real.sqrt 2 / 2) :=
      mul_pos (sub_pos.mpr hf.mem_Ioc.1) (by positivity)
    nlinarith [hsqrt2_sq]
  have hfac : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) =
      (1 + lam) * (1 - lam * (4 * t ^ 2 - 1)) := by ring
  have hneg : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  exact hf.norm_feketeSzego_le μ hneg.ne

end FeketeSzegoInequalities

/-! ### Resonant-Locus and Non-Resonant Witnesses -/

section ResonantAndJointWitnesses

/-- Resonant-curve Fekete–Szegő witness on $H_\Sigma(\lambda, t)$: for every
`t ∈ Set.Ioc (Real.sqrt 2 / 2) 1`, setting `lam = 1 / (4 * t ^ 2 - 1)` yields
`lam ∈ Set.Ico (1 / 3) 1`, simultaneous vanishing of the three Chebyshev Fekete–Szegő denominators,
and the explicit Möbius member `f = fun z ↦ z / (1 - (1 / 8) * z) ∈ H_Σ(lam, t)` satisfying
`a₂ ≠ 0` and, for every `μ ≠ 1`, strict second-branch membership together with
`a₃ - μ * a₂ ^ 2 ≠ 0`. -/
theorem exists_isChebyshevBiMocanu_resonant_feketeSzego {t : ℝ}
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) :
    1 / (4 * t ^ 2 - 1) ∈ Set.Ico (1 / 3 : ℝ) 1 ∧
      (1 + 1 / (4 * t ^ 2 - 1)) ^ 2 -
          4 * (1 / (4 * t ^ 2 - 1) + (1 / (4 * t ^ 2 - 1)) ^ 2) * t ^ 2 = 0 ∧
      4 * (1 + 1 / (4 * t ^ 2 - 1)) * t ^ 2 -
          (1 + 1 / (4 * t ^ 2 - 1)) ^ 2 * (4 * t ^ 2 - 1) = 0 ∧
      2 * (1 + 1 / (4 * t ^ 2 - 1)) -
          2 * (Polynomial.Chebyshev.U ℝ 2).eval t /
            (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 * (1 + 1 / (4 * t ^ 2 - 1)) ^ 2 = 0 ∧
      ∃ f : ℂ → ℂ, IsChebyshevBiMocanu (1 / (4 * t ^ 2 - 1)) t f ∧
        taylorCoeffZero f 2 ≠ 0 ∧
        ∀ μ : ℝ, μ ≠ 1 →
          1 / (8 * (1 + 2 * (1 / (4 * t ^ 2 - 1)))) *
              |(1 + 1 / (4 * t ^ 2 - 1)) ^ 2 / t ^ 2 -
                4 * (1 / (4 * t ^ 2 - 1)) * (1 + 1 / (4 * t ^ 2 - 1))| <
            |μ - 1| ∧
          taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 ≠ 0 := by
  obtain ⟨hlam_mem, hres1, -⟩ := exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero ht
  let lam : ℝ := 1 / (4 * t ^ 2 - 1)
  change lam ∈ Set.Ico (1 / 3 : ℝ) 1 at hlam_mem
  change (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 = 0 at hres1
  have hres2 : 4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1) = 0 := by
    rw [chebyshevFeketeDenom_eq]
    exact hres1
  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
  have hres3 : 2 * (1 + lam) -
      2 * (Polynomial.Chebyshev.U ℝ 2).eval t /
        (Polynomial.Chebyshev.U ℝ 1).eval t ^ 2 * (1 + lam) ^ 2 = 0 := by
    rw [Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_one]
    rw [show 2 * (1 + lam) - 2 * (4 * t ^ 2 - 1) / (2 * t) ^ 2 * (1 + lam) ^ 2 =
      (4 * (1 + lam) * t ^ 2 - (1 + lam) ^ 2 * (4 * t ^ 2 - 1)) / (2 * t ^ 2) by
      field_simp [ht_pos.ne']; ring, hres2, zero_div]
  have hlam_nonneg : 0 ≤ lam := by linarith [hlam_mem.1]
  have hc_bound : (1 + lam) * ‖(1 / 8 : ℂ)‖ ≤ 1 / 4 := by
    rw [show ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) by norm_num]
    linarith [hlam_mem.2]
  refine ⟨hlam_mem, hres1, hres2, hres3, fun z ↦ z / (1 - (1 / 8 : ℂ) * z),
    isChebyshevBiMocanu_div_one_sub_mul hlam_nonneg ht hc_bound, ?_, ?_⟩
  · rw [taylorCoeffZero_div_one_sub_mul_two]
    norm_num
  · intro μ hμ
    refine ⟨?_, ?_⟩
    · rw [abs_chebyshevFeketeThreshold_eq ht_pos, hres2, abs_zero, zero_div, mul_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr hμ)
    · rw [taylorCoeffZero_div_one_sub_mul_three, taylorCoeffZero_div_one_sub_mul_two,
        show (1 / 8 : ℂ) ^ 2 - (μ : ℂ) * (1 / 8 : ℂ) ^ 2 =
          ((1 - μ : ℝ) : ℂ) * (1 / 64 : ℂ) by push_cast; ring]
      exact mul_ne_zero (ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ.symm)) (by norm_num)

/-- Concrete resonant point witness at `lam = 1 / 3` and `t = 1` exhibiting vanishing of both
polynomial forms of the denominator alongside a member `f ∈ H_Σ(1 / 3, 1)` with `a₂ ≠ 0` and
`a₃ - μ * a₂ ^ 2 ≠ 0` for every `μ ≠ 1`. -/
theorem exists_isChebyshevBiMocanu_one_third_one :
    (1 + (1 / 3 : ℝ)) ^ 2 - 4 * ((1 / 3 : ℝ) + (1 / 3 : ℝ) ^ 2) * (1 : ℝ) ^ 2 = 0 ∧
      4 * (1 + (1 / 3 : ℝ)) * (1 : ℝ) ^ 2 -
          (1 + (1 / 3 : ℝ)) ^ 2 * (4 * (1 : ℝ) ^ 2 - 1) = 0 ∧
      ∃ f : ℂ → ℂ, IsChebyshevBiMocanu (1 / 3) 1 f ∧
        taylorCoeffZero f 2 ≠ 0 ∧
        ∀ μ : ℝ, μ ≠ 1 → taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 ≠ 0 := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc (Real.sqrt 2 / 2) 1 := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨by linarith, le_rfl⟩
  obtain ⟨-, -, -, -, f, hf, ha2, hfe⟩ := exists_isChebyshevBiMocanu_resonant_feketeSzego ht1
  rw [show (1 : ℝ) / (4 * (1 : ℝ) ^ 2 - 1) = 1 / 3 by norm_num] at hf
  exact ⟨by norm_num, by norm_num, f, hf, ha2, fun μ hμ ↦ (hfe μ hμ).2⟩

/-- Concrete non-resonant joint witness at `lam = 1 / 2` and `t = 4 / 5` exhibiting
`f ∈ H_Σ(1 / 2, 4 / 5)` with `a₂ ≠ 0`, `a₃ ≠ 0`, nonvanishing denominator in both polynomial forms,
and parameters `μ₁, μ₂ : ℝ` lying strictly inside the first and second Fekete–Szegő branches. -/
theorem exists_isChebyshevBiMocanu_joint_nonresonant_witness :
    ∃ (f : ℂ → ℂ) (μ₁ μ₂ : ℝ),
      IsChebyshevBiMocanu (1 / 2) (4 / 5) f ∧
      (1 + (1 / 2 : ℝ)) ^ 2 - 4 * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2) * (4 / 5 : ℝ) ^ 2 ≠ 0 ∧
      4 * (1 + (1 / 2 : ℝ)) * (4 / 5 : ℝ) ^ 2 -
          (1 + (1 / 2 : ℝ)) ^ 2 * (4 * (4 / 5 : ℝ) ^ 2 - 1) ≠ 0 ∧
      taylorCoeffZero f 2 ≠ 0 ∧
      taylorCoeffZero f 3 ≠ 0 ∧
      |μ₁ - 1| <
        1 / (8 * (1 + 2 * (1 / 2 : ℝ))) *
          |(1 + (1 / 2 : ℝ)) ^ 2 / (4 / 5 : ℝ) ^ 2 - 4 * (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ))| ∧
      1 / (8 * (1 + 2 * (1 / 2 : ℝ))) *
          |(1 + (1 / 2 : ℝ)) ^ 2 / (4 / 5 : ℝ) ^ 2 - 4 * (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ))| <
        |μ₂ - 1| := by
  have ht : (4 / 5 : ℝ) ∈ Set.Ioc (Real.sqrt 2 / 2) 1 := by
    have hsqrt2_lt : Real.sqrt 2 < 8 / 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨by linarith, by norm_num⟩
  have hc : (1 + (1 / 2 : ℝ)) * ‖(1 / 8 : ℂ)‖ ≤ 1 / 4 := by norm_num
  refine ⟨fun z ↦ z / (1 - (1 / 8 : ℂ) * z), 65 / 64, 2,
    isChebyshevBiMocanu_div_one_sub_mul (by norm_num) ht hc,
    by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [taylorCoeffZero_div_one_sub_mul_two]
    norm_num
  · rw [taylorCoeffZero_div_one_sub_mul_three]
    norm_num

end ResonantAndJointWitnesses

end Papers.arxiv_1605_08224
