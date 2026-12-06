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

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import Papers.arxiv_1605_08224.ChebyshevGenerating

/-!
# Chebyshev Bi-Mocanu Function Class and Initial Coefficient Bounds

This module formalizes the normalized Maclaurin expansion, the Chebyshev bi-Mocanu function class
$H_\Sigma(\lambda, t)$ (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu`), concrete Möbius benchmarks
and non-vacuity witnesses, subordinate Schwarz-map coefficient identities, and the initial
Taylor-Maclaurin coefficient bounds $|a_2|$ and $|a_3|$ from Sections 1 and 2 of Şahsene Altınkaya
and Sibel Yalçın, *Chebyshev polynomial coefficient bounds for a subclass of bi-univalent functions*
(`arXiv:1605.08224v2`).

## Main declarations

- **Normalized Maclaurin expansion**:
  - `Papers.arxiv_1605_08224.hasSum_taylorCoeffZero_add_two`,
    `Papers.arxiv_1605_08224.eq_add_tsum_taylorCoeffZero_add_two`: convergent expansion
    $f(z) = z + \sum_{n=0}^\infty a_{n+2} z^{n+2}$ on `Metric.ball (0 : ℂ) 1`.
- **Chebyshev bi-Mocanu class $H_\Sigma(\lambda, t)$**:
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu`: membership in $H_\Sigma(\lambda, t)$ for
    $\lambda \ge 0$ and $t \in (\sqrt{2}/2, 1]$.
  - `Papers.arxiv_1605_08224.isChebyshevBiMocanu_iff_exists_localInverse`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.congr`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.biUnivalentInv`: canonical-inverse independence,
    disc congruence, and involution symmetry.
- **Concrete Möbius members and separation benchmarks**:
  - `Papers.arxiv_1605_08224.taylorCoeffZero_div_one_sub_mul_two`,
    `Papers.arxiv_1605_08224.taylorCoeffZero_div_one_sub_mul_three`,
    `Papers.arxiv_1605_08224.isChebyshevBiMocanu_id`,
    `Papers.arxiv_1605_08224.isChebyshevBiMocanu_div_one_sub_mul`,
    `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_taylorCoeffZero_ne_zero`,
    `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero`,
    `Papers.arxiv_1605_08224.not_isChebyshevBiMocanu_koebeFun`.
- **Subordinate Schwarz-map relations and initial coefficient bounds**:
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.exists_isSchwarzMap_subordinate`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.exists_isSchwarzMap_derived`: subordinated
    Chebyshev series and first/second-order Schwarz-map identities for $f$ and $f^{-1}$.
  - `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_and_three_le`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_zero`,
    `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_of_one_le`.

## Source correspondence

In `__ahsene-Chebyshev-Tamsui.tex` (Sections 1–2, lines 68–380):

- Normalized analytic class $\mathcal{A}$ and expansion `f(z) = z + \sum_{n=2}^\infty a_n z^n` in
  Eq. (1) (lines 70–83): reused `Complex.IsNormalizedAnalytic`, with shifted series
  `hasSum_taylorCoeffZero_add_two` and `eq_add_tsum_taylorCoeffZero_add_two`.
- Univalent class $\mathcal{S}$, Koebe one-quarter radius, inverse series up to $w^4$, and
  bi-univalent class $\Sigma$ (lines 84–106): reused `Complex.IsSchlicht`,
  `Complex.IsSchlicht.rightInvOn_invFunOn_ball_koebeRadius`,
  `Complex.IsSchlicht.rightInvOn_invFunOn_ball_quarter`,
  `Complex.IsSchlicht.hasSum_invFunOn_ball_quarter`, `Complex.IsBiUnivalent`,
  `Complex.biUnivalentInv`, and
  `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_two`–`four`.
- Definition 1 and subordinations in Eqs. (2)–(3) (lines 170–188):
  `IsChebyshevBiMocanu`, `isChebyshevBiMocanu_def`, `isChebyshevBiMocanu_iff`,
  `isChebyshevBiMocanu_iff_exists_localInverse`, `IsChebyshevBiMocanu.congr`,
  `IsChebyshevBiMocanu.biUnivalentInv`.
- Subordinated Chebyshev expansions and coefficient equations in Eqs. (5)–(12)
  (lines 274–333): `IsChebyshevBiMocanu.exists_isSchwarzMap_subordinate`.
- Eliminated Schwarz-coefficient identities in Eqs. (13), (14), (15), (16), (17), and lines
  370–372 (lines 334–373): `IsChebyshevBiMocanu.exists_isSchwarzMap_derived`.
- Section 2 Theorem 2 bounds on $|a_2|$ and $|a_3|$ (lines 258–271, 355–379):
  `IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le`,
  `IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_and_three_le`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_zero`,
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_of_one_le`.

## Formalization notes

- **Vanishing denominator along $(1 + \lambda)^2 = 4(\lambda + \lambda^2) t^2$ in Theorem 2
  (`arXiv:1605.08224v2`, Section 2, lines 261–265 and 351–360)**: For every
  $t \in (\sqrt{2}/2, 1]$, the parameter $\lambda = 1 / (4 t^2 - 1) \in [1/3, 1)$ satisfies the
  standing hypotheses $\lambda \ge 0$ and $t \in (\sqrt{2}/2, 1]$ of Definition 1, yet the
  $a_2^2$ coefficient $2(1 + \lambda) - \frac{2 U_2(t)}{U_1^2(t)} (1 + \lambda)^2$ in Eq. (16) and
  the radical denominator $\sqrt{|(1 + \lambda)^2 - 4(\lambda + \lambda^2) t^2|}$ in Theorem 2's
  $|a_2|$ bound vanish while $H_\Sigma(\lambda, t)$ contains Möbius maps with $a_2 \neq 0$
  (`exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero`). The cleared-denominator
  bounds `IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le` and
  `IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le`, the first-order bound
  `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add` ($|a_2| \le 2 t / (1 + \lambda)$),
  and the $|a_3|$ bound `IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le` hold unconditionally,
  whereas the divided $|a_2|$ bound `IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le` includes the
  explicit nonvanishing hypothesis $(1 + \lambda)^2 - 4(\lambda + \lambda^2) t^2 \neq 0$
  (discharged automatically at $\lambda = 0$ and for $\lambda \ge 1$). See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1605_08224

open Filter Metric Set Topology Complex

/-! ### Normalized Maclaurin Expansion on the Open Unit Disc -/

section NormalizedMaclaurin

/-- Shifted Maclaurin series of a normalized analytic function on `Metric.ball (0 : ℂ) 1`:
`∑_{n = 0}^∞ a_{n + 2} * z ^ (n + 2) = f z - z`. -/
theorem hasSum_taylorCoeffZero_add_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 2) * z ^ (n + 2)) (f z - z) := by
  have hsum := (hasSum_nat_add_iff' 2).mpr (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
  simpa [Finset.sum_range_succ, hf.taylorCoeffZero_eq_zero, hf.taylorCoeffZero_eq_one] using hsum

/-- Normalized Maclaurin expansion on `Metric.ball (0 : ℂ) 1`:
`f z = z + ∑' n : ℕ, a_{n + 2} * z ^ (n + 2)`. -/
theorem eq_add_tsum_taylorCoeffZero_add_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = z + ∑' n : ℕ, taylorCoeffZero f (n + 2) * z ^ (n + 2) := by
  have h := (hasSum_taylorCoeffZero_add_two hf hz).tsum_eq
  linear_combination -h

end NormalizedMaclaurin

/-! ### The Chebyshev Bi-Mocanu Class $H_\Sigma(\lambda, t)$ -/

section ChebyshevBiMocanuClass

/-- **Definition 1** (`__ahsene-Chebyshev-Tamsui.tex:170-188`, Eqs. (2)–(3)): the Chebyshev
bi-Mocanu function class $H_\Sigma(\lambda, t)$ on `Metric.ball (0 : ℂ) 1`: for $\lambda \ge 0$
and $t \in (\sqrt{2}/2, 1]$, bi-univalent functions $f \in \Sigma$ such that both
$\mathcal{M}_\lambda(f)$ and $\mathcal{M}_\lambda(f^{-1})$ are subordinate to the Chebyshev
generating function $H(\cdot, t)$. -/
@[expose] def IsChebyshevBiMocanu (lam t : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ lam ∧ t ∈ Set.Ioc (Real.sqrt 2 / 2) 1 ∧ IsBiUnivalent f ∧
    IsSubordinate (mocanuOp (lam : ℂ) f) (chebyshevGenU t) ∧
    IsSubordinate (mocanuOp (lam : ℂ) (biUnivalentInv f)) (chebyshevGenU t)

/-- Definitional characterization of `IsChebyshevBiMocanu`. -/
theorem isChebyshevBiMocanu_def {lam t : ℝ} {f : ℂ → ℂ} :
    IsChebyshevBiMocanu lam t f ↔
      0 ≤ lam ∧ t ∈ Set.Ioc (Real.sqrt 2 / 2) 1 ∧ IsBiUnivalent f ∧
        IsSubordinate (mocanuOp (lam : ℂ) f) (chebyshevGenU t) ∧
        IsSubordinate (mocanuOp (lam : ℂ) (biUnivalentInv f)) (chebyshevGenU t) :=
  Iff.rfl

/-- Characterization of `IsChebyshevBiMocanu`. -/
theorem isChebyshevBiMocanu_iff {lam t : ℝ} {f : ℂ → ℂ} :
    IsChebyshevBiMocanu lam t f ↔
      0 ≤ lam ∧ t ∈ Set.Ioc (Real.sqrt 2 / 2) 1 ∧ IsBiUnivalent f ∧
        IsSubordinate (mocanuOp (lam : ℂ) f) (chebyshevGenU t) ∧
        IsSubordinate (mocanuOp (lam : ℂ) (biUnivalentInv f)) (chebyshevGenU t) :=
  Iff.rfl

/-- Nonnegativity `0 ≤ lam` of the Mocanu parameter for `IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.nonneg {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : 0 ≤ lam :=
  hf.1

/-- Parameter range `t ∈ (√2 / 2, 1]` for `IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.mem_Ioc {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1 :=
  hf.2.1

/-- Strict positivity `0 < t` of the Chebyshev parameter for `IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.pos_right {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : 0 < t := by
  have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
  exact hsqrt.trans hf.mem_Ioc.1

/-- Closed-interval inclusion `t ∈ [-1, 1]` for `IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.mem_Icc_right {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hf.pos_right], hf.mem_Ioc.2⟩

/-- Every member of `IsChebyshevBiMocanu` belongs to `Complex.IsBiUnivalent`. -/
theorem IsChebyshevBiMocanu.isBiUnivalent {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : IsBiUnivalent f :=
  hf.2.2.1

/-- Every member of `IsChebyshevBiMocanu` belongs to `Complex.IsSchlicht`. -/
theorem IsChebyshevBiMocanu.isSchlicht {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : IsSchlicht f :=
  hf.isBiUnivalent.isSchlicht

/-- Every member of `IsChebyshevBiMocanu` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsChebyshevBiMocanu.isNormalizedAnalytic {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) : IsNormalizedAnalytic f :=
  hf.isBiUnivalent.isNormalizedAnalytic

/-- Forward Mocanu subordination `IsSubordinate (mocanuOp lam f) (chebyshevGenU t)` for
`IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.isSubordinate {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    IsSubordinate (mocanuOp (lam : ℂ) f) (chebyshevGenU t) :=
  hf.2.2.2.1

/-- Inverse Mocanu subordination
`IsSubordinate (mocanuOp lam (biUnivalentInv f)) (chebyshevGenU t)` for
`IsChebyshevBiMocanu`. -/
theorem IsChebyshevBiMocanu.isSubordinate_biUnivalentInv {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    IsSubordinate (mocanuOp (lam : ℂ) (biUnivalentInv f)) (chebyshevGenU t) :=
  hf.2.2.2.2

/-- Witness-independent characterization of `IsChebyshevBiMocanu`: membership holds if and
only if `0 ≤ lam`, `t ∈ (√2 / 2, 1]`, `IsSchlicht f`, `mocanuOp lam f` is subordinate to
`chebyshevGenU t`, and there exists a schlicht local inverse `g` of `f` at `0` whose Mocanu
combination `mocanuOp lam g` is subordinate to `chebyshevGenU t`. -/
theorem isChebyshevBiMocanu_iff_exists_localInverse {lam t : ℝ} {f : ℂ → ℂ} :
    IsChebyshevBiMocanu lam t f ↔
      0 ≤ lam ∧ t ∈ Set.Ioc (Real.sqrt 2 / 2) 1 ∧ IsSchlicht f ∧
        IsSubordinate (mocanuOp (lam : ℂ) f) (chebyshevGenU t) ∧
        ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g ∧
          IsSubordinate (mocanuOp (lam : ℂ) g) (chebyshevGenU t) := by
  refine ⟨fun hf ↦ ⟨hf.nonneg, hf.mem_Ioc, hf.isSchlicht, hf.isSubordinate,
    biUnivalentInv f, hf.isBiUnivalent.isSchlicht_biUnivalentInv,
    hf.isBiUnivalent.isLocalInverseAtZero_biUnivalentInv, hf.isSubordinate_biUnivalentInv⟩, ?_⟩
  rintro ⟨hlam, ht, hsch, hsub_f, g, hg_sch, hg_inv, hsub_g⟩
  have hbi : IsBiUnivalent f := isBiUnivalent_iff.mpr ⟨hsch, g, hg_sch, hg_inv⟩
  have heq_g : Set.EqOn g (biUnivalentInv f) (Metric.ball 0 1) :=
    hbi.eqOn_biUnivalentInv hg_sch.differentiableOn hg_inv
  obtain ⟨ν, hν, heq_ν⟩ := isSubordinate_iff.mp hsub_g
  have hsub_inv : IsSubordinate (mocanuOp (lam : ℂ) (biUnivalentInv f)) (chebyshevGenU t) :=
    isSubordinate_iff.mpr ⟨ν, hν, (mocanuOp_congr_ball (lam : ℂ) heq_g).symm.trans heq_ν⟩
  exact isChebyshevBiMocanu_iff.mpr ⟨hlam, ht, hbi, hsub_f, hsub_inv⟩

/-- Membership in `IsChebyshevBiMocanu` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsChebyshevBiMocanu.congr {lam t : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsChebyshevBiMocanu lam t f₂ := by
  obtain ⟨hlam, ht, hsch₁, hsub₁, g, hg_sch, hg_inv₁, hsub_g⟩ :=
    isChebyshevBiMocanu_iff_exists_localInverse.mp hf
  have hinv' := isLocalInverseAtZero_iff.mp hg_inv₁
  have hg_mem : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hinv'.1.continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hinv'.2.1]; exact mem_ball_self one_pos))
  have hg_inv₂ : IsLocalInverseAtZero f₂ g := by
    refine isLocalInverseAtZero_iff.mpr ⟨hinv'.1, hinv'.2.1, ?_⟩
    filter_upwards [hg_mem, hinv'.2.2] with w hw hfg
    rw [Function.comp_apply, ← heq hw]
    exact hfg
  exact isChebyshevBiMocanu_iff_exists_localInverse.mpr
    ⟨hlam, ht, hsch₁.congr heq, hsub₁.congr_left (mocanuOp_congr_ball (lam : ℂ) heq),
      g, hg_sch, hg_inv₂, hsub_g⟩

/-- Involution symmetry of $H_\Sigma(\lambda, t)$: if `IsChebyshevBiMocanu lam t f`, then
`IsChebyshevBiMocanu lam t (biUnivalentInv f)`. -/
theorem IsChebyshevBiMocanu.biUnivalentInv {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    IsChebyshevBiMocanu lam t (biUnivalentInv f) :=
  isChebyshevBiMocanu_iff_exists_localInverse.mpr
    ⟨hf.nonneg, hf.mem_Ioc, hf.isBiUnivalent.isSchlicht_biUnivalentInv,
      hf.isSubordinate_biUnivalentInv, f, hf.isSchlicht,
      hf.isSchlicht.isLocalInverseAtZero_symm hf.isBiUnivalent.isLocalInverseAtZero_biUnivalentInv,
      hf.isSubordinate⟩

end ChebyshevBiMocanuClass

/-! ### Concrete Möbius Inhabitation and Separation Benchmarks -/

section Benchmarks

private lemma derivs_div_one_sub_mul_zero (c : ℂ) :
    iteratedDeriv 2 (fun z : ℂ ↦ z / (1 - c * z)) 0 = 2 * c ∧
      iteratedDeriv 3 (fun z : ℂ ↦ z / (1 - c * z)) 0 = 6 * c ^ 2 := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - c * z)
  have hd1 : ∀ {z : ℂ}, 1 - c * z ≠ 0 → HasDerivAt f (1 / (1 - c * z) ^ 2) z := fun {z} hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' z).fun_div hlin hz).congr_deriv (by field_simp [hz]; ring)
  have hd2 : ∀ {z : ℂ}, 1 - c * z ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ 1 / (1 - c * w) ^ 2) (2 * c / (1 - c * z) ^ 3) z := fun {z} hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
    exact ((hasDerivAt_const z (1 : ℂ)).fun_div (hlin.fun_pow 2) (pow_ne_zero 2 hz)).congr_deriv
      (by field_simp [hz]; ring)
  have hd3_0 : HasDerivAt (fun w : ℂ ↦ 2 * c / (1 - c * w) ^ 3)
      (6 * c ^ 2 / (1 - c * 0) ^ 4) 0 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul c).const_sub (1 : ℂ)
    exact ((hasDerivAt_const (0 : ℂ) (2 * c)).fun_div (hlin.fun_pow 3) (by norm_num)).congr_deriv
      (by simp; ring)
  have hden_ev : ∀ᶠ w in 𝓝 (0 : ℂ), 1 - c * w ≠ 0 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ 1 - c * w) 0 := by fun_prop
    exact hcont.eventually_ne (by simp)
  have hev1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ 1 / (1 - c * w) ^ 2 := by
    filter_upwards [hden_ev] with w hw
    exact (hd1 hw).deriv
  have hev2 : deriv (deriv f) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ 2 * c / (1 - c * w) ^ 3 := by
    filter_upwards [hev1.eventuallyEq_nhds, hden_ev] with w he hw
    exact he.deriv_eq.trans (hd2 hw).deriv
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using hev2.self_of_nhds
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    simpa using hev2.deriv_eq.trans hd3_0.deriv

/-- Second Maclaurin coefficient of the Möbius map `z ↦ z / (1 - c * z)` at the origin: `c`. -/
theorem taylorCoeffZero_div_one_sub_mul_two (c : ℂ) :
    taylorCoeffZero (fun z : ℂ ↦ z / (1 - c * z)) 2 = c := by
  rw [taylorCoeffZero_two, (derivs_div_one_sub_mul_zero c).1]
  ring

/-- Third Maclaurin coefficient of the Möbius map `z ↦ z / (1 - c * z)` at the origin: `c ^ 2`. -/
theorem taylorCoeffZero_div_one_sub_mul_three (c : ℂ) :
    taylorCoeffZero (fun z : ℂ ↦ z / (1 - c * z)) 3 = c ^ 2 := by
  rw [taylorCoeffZero_three, (derivs_div_one_sub_mul_zero c).2]
  ring

private lemma isSubordinate_mocanuOp_div_one_sub_mul {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) {c : ℂ} (hc : (1 + lam) * ‖c‖ ≤ 1 / 4) :
    IsSubordinate (mocanuOp (lam : ℂ) (fun z : ℂ ↦ z / (1 - c * z))) (chebyshevGenU t) := by
  have hc_le_quarter : ‖c‖ ≤ 1 / 4 := by
    nlinarith [norm_nonneg c]
  have hc_le_one : ‖c‖ ≤ 1 := by linarith
  have hlamc_le_quarter : lam * ‖c‖ ≤ 1 / 4 := by
    nlinarith [norm_nonneg c]
  let ζ : ℂ → ℂ := fun z ↦ (1 + (lam : ℂ)) * c * z / (1 + (lam : ℂ) * c * z)
  have hden_ge : ∀ z ∈ Metric.ball (0 : ℂ) 1, (3 / 4 : ℝ) ≤ ‖1 + (lam : ℂ) * c * z‖ :=
    fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hprod : ‖(lam : ℂ) * c * z‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlam]
        have h1 : lam * ‖c‖ * ‖z‖ ≤ lam * ‖c‖ * 1 :=
          mul_le_mul_of_nonneg_left hz1.le (mul_nonneg hlam (norm_nonneg c))
        linarith
      have htri : (1 : ℝ) ≤ ‖1 + (lam : ℂ) * c * z‖ + ‖(lam : ℂ) * c * z‖ := by
        simpa using norm_sub_le (1 + (lam : ℂ) * c * z) ((lam : ℂ) * c * z)
      linarith
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (lam : ℂ) * c * z ≠ 0 := fun z hz h0 ↦ by
    have hge := hden_ge z hz
    rw [h0, norm_zero] at hge
    linarith
  have hζ_diff : DifferentiableOn ℂ ζ (Metric.ball 0 1) :=
    ((differentiableOn_const ((1 + (lam : ℂ)) * c)).mul differentiableOn_id).div
      ((differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_const ((lam : ℂ) * c)).mul differentiableOn_id))
      hden_ne
  have hζ0 : ζ 0 = 0 := by simp [ζ]
  have hζ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ζ z‖ ≤ 1 / 3 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1lam : ‖(1 + (lam : ℂ))‖ = 1 + lam := by
      rw [show (1 + (lam : ℂ)) = ((1 + lam : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hnum : ‖(1 + (lam : ℂ)) * c * z‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, h1lam]
      have h1 : (1 + lam) * ‖c‖ * ‖z‖ ≤ (1 + lam) * ‖c‖ * 1 :=
        mul_le_mul_of_nonneg_left hz1.le (mul_nonneg (by linarith) (norm_nonneg c))
      linarith
    have hden_pos : (0 : ℝ) < ‖1 + (lam : ℂ) * c * z‖ := by linarith [hden_ge z hz]
    dsimp only [ζ]
    rw [norm_div, div_le_iff₀ hden_pos]
    linarith [hden_ge z hz]
  have h1ζ_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ζ z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (by linarith [hζ_le z hz])).ne_zero
  have hsub := isSubordinate_inv_one_sub_chebyshevGenU ht hζ_diff hζ0 hζ_le h1ζ_ne
  refine hsub.congr_left fun z hz ↦ ?_
  have hcz_ne : 1 - c * z ≠ 0 := by
    have hlt : ‖c * z‖ < 1 := by
      rw [norm_mul]
      calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc_le_one (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hlamcz_ne : 1 + (lam : ℂ) * c * z ≠ 0 := hden_ne z hz
  have h1ζ_eq : 1 - ζ z = (1 - c * z) / (1 + (lam : ℂ) * c * z) := by
    dsimp only [ζ]
    field_simp [hlamcz_ne]
    ring
  dsimp only
  rw [mocanuOp_div_one_sub_mul hc_le_one hz, h1ζ_eq, inv_div]

/-- For every `0 ≤ lam`, `t ∈ (√2 / 2, 1]`, and `c : ℂ` satisfying `(1 + lam) * ‖c‖ ≤ 1 / 4`, the
Möbius function `z ↦ z / (1 - c * z)` belongs to `IsChebyshevBiMocanu lam t`. -/
theorem isChebyshevBiMocanu_div_one_sub_mul {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) {c : ℂ} (hc : (1 + lam) * ‖c‖ ≤ 1 / 4) :
    IsChebyshevBiMocanu lam t (fun z : ℂ ↦ z / (1 - c * z)) := by
  have hc_le_one : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have hnc : (1 + lam) * ‖-c‖ ≤ 1 / 4 := by simpa only [norm_neg] using hc
  have hg_sch : IsSchlicht (fun w : ℂ ↦ w / (1 + c * w)) :=
    (isBiUnivalent_div_one_sub_mul (c := -c) (by simpa using hc_le_one)).isSchlicht.congr
      fun w _ ↦ by simp [sub_eq_add_neg, neg_mul]
  have hsub_g : IsSubordinate (mocanuOp (lam : ℂ) (fun w : ℂ ↦ w / (1 + c * w)))
      (chebyshevGenU t) :=
    (isSubordinate_mocanuOp_div_one_sub_mul hlam ht hnc).congr_left
      (mocanuOp_congr_ball (lam : ℂ) fun w _ ↦ by simp [sub_eq_add_neg, neg_mul])
  exact isChebyshevBiMocanu_iff_exists_localInverse.mpr
    ⟨hlam, ht, (isBiUnivalent_div_one_sub_mul hc_le_one).isSchlicht,
      isSubordinate_mocanuOp_div_one_sub_mul hlam ht hc,
      fun w ↦ w / (1 + c * w), hg_sch, isLocalInverseAtZero_div_one_add_mul c, hsub_g⟩

/-- The identity map belongs to `IsChebyshevBiMocanu lam t` for all `0 ≤ lam` and
`t ∈ (√2 / 2, 1]`. -/
theorem isChebyshevBiMocanu_id {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) :
    IsChebyshevBiMocanu lam t id :=
  (isChebyshevBiMocanu_div_one_sub_mul hlam ht (c := 0) (by simp)).congr fun z _ ↦ by simp

/-- Non-degenerate inhabitation of $H_\Sigma(\lambda, t)$: for every `0 ≤ lam` and
`t ∈ (√2 / 2, 1]`, there exists `f ∈ Complex.IsChebyshevBiMocanu lam t` with nonvanishing second
and third Maclaurin coefficients `a₂ ≠ 0` and `a₃ ≠ 0`. -/
theorem exists_isChebyshevBiMocanu_taylorCoeffZero_ne_zero {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) :
    ∃ f : ℂ → ℂ, IsChebyshevBiMocanu lam t f ∧
      taylorCoeffZero f 2 ≠ 0 ∧ taylorCoeffZero f 3 ≠ 0 := by
  let r : ℝ := 1 / (4 * (1 + lam))
  have hr_pos : 0 < r := by positivity
  let c : ℂ := (r : ℂ)
  have hc_ne : c ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hc_bound : (1 + lam) * ‖c‖ ≤ 1 / 4 := by
    dsimp only [c, r]
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have h1lam : (1 + lam) ≠ 0 := by linarith
    field_simp [h1lam]
    linarith
  refine ⟨fun z ↦ z / (1 - c * z), isChebyshevBiMocanu_div_one_sub_mul hlam ht hc_bound, ?_, ?_⟩
  · rw [taylorCoeffZero_div_one_sub_mul_two]
    exact hc_ne
  · rw [taylorCoeffZero_div_one_sub_mul_three]
    exact pow_ne_zero 2 hc_ne

/-- Resonant-curve witness on $H_\Sigma(\lambda, t)$: for every `t ∈ (√2 / 2, 1]`, setting
`lam = 1 / (4 * t ^ 2 - 1)` yields `lam ∈ [1 / 3, 1)` (hence `0 ≤ lam`),
`(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 = 0`, and a function
`f ∈ Complex.IsChebyshevBiMocanu lam t` with `taylorCoeffZero f 2 ≠ 0`. -/
theorem exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero {t : ℝ}
    (ht : t ∈ Set.Ioc (Real.sqrt 2 / 2) 1) :
    1 / (4 * t ^ 2 - 1) ∈ Set.Ico (1 / 3 : ℝ) 1 ∧
      (1 + 1 / (4 * t ^ 2 - 1)) ^ 2 -
          4 * (1 / (4 * t ^ 2 - 1) + (1 / (4 * t ^ 2 - 1)) ^ 2) * t ^ 2 = 0 ∧
      ∃ f : ℂ → ℂ, IsChebyshevBiMocanu (1 / (4 * t ^ 2 - 1)) t f ∧
        taylorCoeffZero f 2 ≠ 0 := by
  let lam : ℝ := 1 / (4 * t ^ 2 - 1)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
  have ht_sq_gt : (1 / 2 : ℝ) < t ^ 2 := by
    have hsub : 0 < (t - Real.sqrt 2 / 2) * (t + Real.sqrt 2 / 2) :=
      mul_pos (sub_pos.mpr ht.1) (by positivity)
    nlinarith [hsqrt2_sq]
  have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith [ht.2]
  have hden_gt_one : 1 < 4 * t ^ 2 - 1 := by linarith
  have hden_pos : 0 < 4 * t ^ 2 - 1 := by linarith
  have hlam_mem : lam ∈ Set.Ico (1 / 3 : ℝ) 1 := by
    dsimp only [lam]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos]
      linarith
    · rw [div_lt_one hden_pos]
      exact hden_gt_one
  have hres : (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 = 0 := by
    dsimp only [lam]
    field_simp [hden_pos.ne']
    ring
  have hlam_nonneg : 0 ≤ lam := by linarith [hlam_mem.1]
  obtain ⟨f, hf, ha2, -⟩ := exists_isChebyshevBiMocanu_taylorCoeffZero_ne_zero hlam_nonneg ht
  exact ⟨hlam_mem, hres, f, hf, ha2⟩

/-- The Koebe function does not belong to `IsChebyshevBiMocanu lam t` for any parameters
`lam, t : ℝ`. -/
theorem not_isChebyshevBiMocanu_koebeFun (lam t : ℝ) :
    ¬ IsChebyshevBiMocanu lam t koebeFun :=
  fun h ↦ not_isBiUnivalent_koebeFun h.isBiUnivalent

end Benchmarks

/-! ### Subordinate Schwarz-Map Coefficient Identities -/

section SchwarzRelations

/-- Subordinated Chebyshev power series and first/second-order Schwarz-map Taylor coefficient
relations for any `f ∈ Complex.IsChebyshevBiMocanu lam t`. -/
theorem IsChebyshevBiMocanu.exists_isSchwarzMap_subordinate {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    ∃ ω ν : ℂ → ℂ, IsSchwarzMap ω ∧ IsSchwarzMap ν ∧
      (∀ z ∈ Metric.ball 0 1,
        HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * ω z ^ n)
          (mocanuOp (lam : ℂ) f z)) ∧
      (∀ w ∈ Metric.ball 0 1,
        HasSum (fun n : ℕ ↦ (((Polynomial.Chebyshev.U ℝ n).eval t : ℝ) : ℂ) * ν w ^ n)
          (mocanuOp (lam : ℂ) (Complex.biUnivalentInv f) w)) ∧
      (1 + (lam : ℂ)) * taylorCoeffZero f 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ω 1 ∧
      2 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 3 -
          (1 + 3 * (lam : ℂ)) * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ω 2 +
          (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2 ∧
      -(1 + (lam : ℂ)) * taylorCoeffZero f 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ν 1 ∧
      2 * (1 + 2 * (lam : ℂ)) * (2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3) -
          (1 + 3 * (lam : ℂ)) * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) * taylorCoeffZero ν 2 +
          (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) * taylorCoeffZero ν 1 ^ 2 := by
  obtain ⟨ω, hω, heq_ω⟩ := isSubordinate_iff.mp hf.isSubordinate
  obtain ⟨ν, hν, heq_ν⟩ := isSubordinate_iff.mp hf.isSubordinate_biUnivalentInv
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := hf.mem_Icc_right
  have hg_norm : IsNormalizedAnalytic (Complex.biUnivalentInv f) :=
    hf.isBiUnivalent.isBiUnivalent_biUnivalentInv.isNormalizedAnalytic
  refine ⟨ω, ν, hω, hν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [heq_ω hz, Function.comp_apply]
    exact hasSum_chebyshevGenU_comp_isSchwarzMap ht_Icc hω hz
  · intro w hw
    rw [heq_ν hw, Function.comp_apply]
    exact hasSum_chebyshevGenU_comp_isSchwarzMap ht_Icc hν hw
  · have h1 := taylorCoeffZero_congr_ball heq_ω 1
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_mocanuOp_one] at h1
    exact h1.trans (taylorCoeffZero_chebyshevGenU_comp_one ht_Icc hω)
  · have h2 := taylorCoeffZero_congr_ball heq_ω 2
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_mocanuOp_two] at h2
    exact h2.trans (taylorCoeffZero_chebyshevGenU_comp_two ht_Icc hω)
  · have h1 := taylorCoeffZero_congr_ball heq_ν 1
    rw [hg_norm.taylorCoeffZero_mocanuOp_one,
      hf.isBiUnivalent.taylorCoeffZero_biUnivalentInv_two, mul_neg, ← neg_mul] at h1
    exact h1.trans (taylorCoeffZero_chebyshevGenU_comp_one ht_Icc hν)
  · have h2 := taylorCoeffZero_congr_ball heq_ν 2
    rw [hg_norm.taylorCoeffZero_mocanuOp_two,
      hf.isBiUnivalent.taylorCoeffZero_biUnivalentInv_three,
      hf.isBiUnivalent.taylorCoeffZero_biUnivalentInv_two, neg_sq] at h2
    exact h2.trans (taylorCoeffZero_chebyshevGenU_comp_two ht_Icc hν)

/-- Eliminated Schwarz-map identities for `f ∈ Complex.IsChebyshevBiMocanu lam t`, expressing
`c₁ = -d₁`, `a₂ ^ 2`, `a₃ - a₂ ^ 2`, and `a₃` in terms of the first and second Taylor coefficients
of a pair of Schwarz maps `ω, ν`. -/
theorem IsChebyshevBiMocanu.exists_isSchwarzMap_derived {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    ∃ ω ν : ℂ → ℂ, IsSchwarzMap ω ∧ IsSchwarzMap ν ∧
      taylorCoeffZero ω 1 = -taylorCoeffZero ν 1 ∧
      2 * (1 + (lam : ℂ)) ^ 2 * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 *
          (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) ∧
      (4 * (1 + 2 * (lam : ℂ)) - 2 * (1 + 3 * (lam : ℂ))) * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
            (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) +
          (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) *
            (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) ∧
      (2 * (1 + (lam : ℂ)) -
          2 * (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) /
            (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 * (1 + (lam : ℂ)) ^ 2) *
          taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) ∧
      (((1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 : ℝ) : ℂ) * taylorCoeffZero f 2 ^ 2 =
        4 * (t : ℂ) ^ 3 * (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) ∧
      4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 3 -
          4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
            (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) +
          (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) *
            (taylorCoeffZero ω 1 ^ 2 - taylorCoeffZero ν 1 ^ 2) ∧
      taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
          (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) ∧
      taylorCoeffZero f 3 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 / (2 * (1 + (lam : ℂ)) ^ 2) *
            (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) +
          (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
            (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) := by
  obtain ⟨ω, ν, hω, hν, -, -, heq9, heq10, heq11, heq12⟩ := hf.exists_isSchwarzMap_subordinate
  have ht_pos : 0 < t := hf.pos_right
  have hlam : 0 ≤ lam := hf.nonneg
  have hU1 : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) = 2 * (t : ℂ) := by
    rw [Polynomial.Chebyshev.U_one]
    simp
  have hU2 : (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) = 4 * (t : ℂ) ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.U_two]
    simp
  have hU1_ne : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ≠ 0 := by
    rw [hU1]
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ht_pos.ne')
  have h1lam_ne : (1 + (lam : ℂ)) ≠ 0 := by
    rw [show (1 + (lam : ℂ)) = ((1 + lam : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have h12lam_ne : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    rw [show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  have heq13 : taylorCoeffZero ω 1 = -taylorCoeffZero ν 1 := by
    have hsum : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
        (taylorCoeffZero ω 1 + taylorCoeffZero ν 1) = 0 := by
      linear_combination -(heq9 + heq11)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left hU1_ne)
  have heq14 : 2 * (1 + (lam : ℂ)) ^ 2 * taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 *
        (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) := by
    have hsq9 := congrArg (fun z : ℂ ↦ z ^ 2) heq9
    have hsq11 := congrArg (fun z : ℂ ↦ z ^ 2) heq11
    linear_combination hsq9 + hsq11
  have heq16 : (4 * (1 + 2 * (lam : ℂ)) - 2 * (1 + 3 * (lam : ℂ))) * taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) +
        (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) *
          (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) := by
    linear_combination heq10 + heq12
  have heq17 : (2 * (1 + (lam : ℂ)) -
        2 * (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) /
          (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 * (1 + (lam : ℂ)) ^ 2) *
        taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
        (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) := by
    have hU1_sq_ne : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 hU1_ne
    apply mul_left_cancel₀ hU1_sq_ne
    have hstep : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 *
        ((2 * (1 + (lam : ℂ)) -
            2 * (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) /
              (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 * (1 + (lam : ℂ)) ^ 2) *
          taylorCoeffZero f 2 ^ 2) =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 *
          ((4 * (1 + 2 * (lam : ℂ)) - 2 * (1 + 3 * (lam : ℂ))) * taylorCoeffZero f 2 ^ 2) -
        (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) *
          (2 * (1 + (lam : ℂ)) ^ 2 * taylorCoeffZero f 2 ^ 2) := by
      field_simp [hU1_sq_ne]
      ring
    rw [hstep, heq16, heq14]
    ring
  have heq17_poly :
      (((1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 : ℝ) : ℂ) * taylorCoeffZero f 2 ^ 2 =
        4 * (t : ℂ) ^ 3 * (taylorCoeffZero ω 2 + taylorCoeffZero ν 2) := by
    have htc_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
    have h17' := heq17
    rw [hU1, hU2] at h17'
    push_cast
    field_simp [htc_ne] at h17'
    linear_combination h17'
  have heq18 : 4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 3 -
        4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
          (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) +
        (((Polynomial.Chebyshev.U ℝ 2).eval t : ℝ) : ℂ) *
          (taylorCoeffZero ω 1 ^ 2 - taylorCoeffZero ν 1 ^ 2) := by
    linear_combination heq10 - heq12
  have heq18_simp : taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
        (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) := by
    have h4_ne : (4 * (1 + 2 * (lam : ℂ))) ≠ 0 := mul_ne_zero (by norm_num) h12lam_ne
    have h18' := heq18
    rw [heq13, neg_sq, sub_self, mul_zero, add_zero] at h18'
    apply mul_left_cancel₀ h4_ne
    calc 4 * (1 + 2 * (lam : ℂ)) * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2)
        = 4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 3 -
            4 * (1 + 2 * (lam : ℂ)) * taylorCoeffZero f 2 ^ 2 := by ring
      _ = (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) *
            (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) := h18'
      _ = 4 * (1 + 2 * (lam : ℂ)) *
            ((((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
              (taylorCoeffZero ω 2 - taylorCoeffZero ν 2)) := by
            field_simp [h4_ne]
  have ha3_eq : taylorCoeffZero f 3 =
      (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 / (2 * (1 + (lam : ℂ)) ^ 2) *
          (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) +
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
          (taylorCoeffZero ω 2 - taylorCoeffZero ν 2) := by
    have h2_ne : (2 * (1 + (lam : ℂ)) ^ 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 h1lam_ne)
    have ha2_sq : taylorCoeffZero f 2 ^ 2 =
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 / (2 * (1 + (lam : ℂ)) ^ 2) *
          (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) := by
      apply mul_left_cancel₀ h2_ne
      rw [heq14]
      field_simp [h2_ne]
    linear_combination heq18_simp + ha2_sq
  exact ⟨ω, ν, hω, hν, heq13, heq14, heq16, heq17, heq17_poly, heq18, heq18_simp, ha3_eq⟩

end SchwarzRelations

/-! ### Initial Coefficient Bounds for $H_\Sigma(\lambda, t)$ -/

section CoefficientBounds

/-- **Theorem 2** (`__ahsene-Chebyshev-Tamsui.tex:258-271`), unconditional cleared-denominator
quadratic bound on `a₂` for `f ∈ H_Σ(lam, t)`:
`|(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| * ‖taylorCoeffZero f 2‖ ^ 2 ≤ 8 * t ^ 3`. -/
theorem IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| * ‖taylorCoeffZero f 2‖ ^ 2 ≤ 8 * t ^ 3 := by
  obtain ⟨ω, ν, hω, hν, -, -, -, -, heq17_poly, -, -, -⟩ := hf.exists_isSchwarzMap_derived
  have ht_pos : 0 < t := hf.pos_right
  have hnorm := congrArg norm heq17_poly
  rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow, norm_mul, norm_mul,
    show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, norm_pow, norm_real,
    Real.norm_of_nonneg ht_pos.le] at hnorm
  have hsum_le : ‖taylorCoeffZero ω 2 + taylorCoeffZero ν 2‖ ≤ 2 :=
    (norm_add_le _ _).trans
      (by linarith [hω.norm_taylorCoeffZero_le_one 2, hν.norm_taylorCoeffZero_le_one 2])
  rw [hnorm]
  have h4t3_nonneg : 0 ≤ 4 * t ^ 3 := by positivity
  nlinarith

/-- **Theorem 2** (`__ahsene-Chebyshev-Tamsui.tex:258-271`), unconditional cleared-denominator
radical bound on `a₂` for `f ∈ H_Σ(lam, t)`:
`√|(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| * ‖taylorCoeffZero f 2‖ ≤ 2 * t * √(2 * t)`. -/
theorem IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| * ‖taylorCoeffZero f 2‖ ≤
      2 * t * Real.sqrt (2 * t) := by
  have ht_pos : 0 < t := hf.pos_right
  have hsq := Real.sqrt_le_sqrt hf.abs_mul_norm_taylorCoeffZero_two_sq_le
  have hlhs : Real.sqrt (|(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| *
      ‖taylorCoeffZero f 2‖ ^ 2) =
      Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| * ‖taylorCoeffZero f 2‖ := by
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hrhs : Real.sqrt (8 * t ^ 3) = 2 * t * Real.sqrt (2 * t) := by
    rw [show 8 * t ^ 3 = (2 * t) ^ 2 * (2 * t) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  rwa [hlhs, hrhs] at hsq

/-- Unconditional first-order bound on `a₂` for `f ∈ H_Σ(lam, t)`:
`‖taylorCoeffZero f 2‖ ≤ 2 * t / (1 + lam)`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 * t / (1 + lam) := by
  obtain ⟨ω, -, hω, -, -, -, heq9, -, -, -⟩ := hf.exists_isSchwarzMap_subordinate
  have ht_pos : 0 < t := hf.pos_right
  have hlam : 0 ≤ lam := hf.nonneg
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hU1 : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) = 2 * (t : ℂ) := by
    rw [Polynomial.Chebyshev.U_one]
    simp
  have hnorm := congrArg norm heq9
  rw [hU1, show (1 + (lam : ℂ)) = ((1 + lam : ℝ) : ℂ) by push_cast; ring,
    norm_mul, norm_real, Real.norm_of_nonneg h1lam_pos.le, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_real, Real.norm_of_nonneg ht_pos.le] at hnorm
  rw [le_div_iff₀ h1lam_pos, mul_comm]
  rw [hnorm]
  nlinarith [hω.norm_taylorCoeffZero_le_one 1]

/-- **Theorem 2** (`__ahsene-Chebyshev-Tamsui.tex:258-271`), second-coefficient bound for
`f ∈ H_Σ(lam, t)` away from the resonant curve
`(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 = 0`:
`‖a₂‖ ≤ 2 * t * √(2 * t) / √|(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2|`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f)
    (hden : (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 ≠ 0) :
    ‖taylorCoeffZero f 2‖ ≤
      2 * t * Real.sqrt (2 * t) / Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| := by
  have hsqrt_pos : 0 < Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| :=
    Real.sqrt_pos.mpr (abs_pos.mpr hden)
  rw [le_div_iff₀ hsqrt_pos, mul_comm]
  exact hf.sqrt_mul_norm_taylorCoeffZero_two_le

/-- **Theorem 2** (`__ahsene-Chebyshev-Tamsui.tex:258-271`), unconditional third-coefficient
bound for `f ∈ H_Σ(lam, t)`: `‖a₃‖ ≤ 4 * t ^ 2 / (1 + lam) ^ 2 + t / (1 + 2 * lam)`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) :
    ‖taylorCoeffZero f 3‖ ≤ 4 * t ^ 2 / (1 + lam) ^ 2 + t / (1 + 2 * lam) := by
  obtain ⟨ω, ν, hω, hν, -, -, -, -, -, -, -, ha3_eq⟩ := hf.exists_isSchwarzMap_derived
  have ht_pos : 0 < t := hf.pos_right
  have hlam : 0 ≤ lam := hf.nonneg
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h12lam_pos : 0 < 1 + 2 * lam := by linarith
  have hU1 : (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) = 2 * (t : ℂ) := by
    rw [Polynomial.Chebyshev.U_one]
    simp
  have hc1 : ‖taylorCoeffZero ω 1‖ ^ 2 ≤ 1 := by
    nlinarith [hω.norm_taylorCoeffZero_le_one 1, norm_nonneg (taylorCoeffZero ω 1)]
  have hd1 : ‖taylorCoeffZero ν 1‖ ^ 2 ≤ 1 := by
    nlinarith [hν.norm_taylorCoeffZero_le_one 1, norm_nonneg (taylorCoeffZero ν 1)]
  have hsum1 : ‖taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2‖ ≤ 2 := by
    calc ‖taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2‖
        ≤ ‖taylorCoeffZero ω 1 ^ 2‖ + ‖taylorCoeffZero ν 1 ^ 2‖ := norm_add_le _ _
      _ = ‖taylorCoeffZero ω 1‖ ^ 2 + ‖taylorCoeffZero ν 1‖ ^ 2 := by rw [norm_pow, norm_pow]
      _ ≤ 2 := by linarith
  have hdiff2 : ‖taylorCoeffZero ω 2 - taylorCoeffZero ν 2‖ ≤ 2 :=
    (norm_sub_le _ _).trans
      (by linarith [hω.norm_taylorCoeffZero_le_one 2, hν.norm_taylorCoeffZero_le_one 2])
  have hcoef1 : ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 /
      (2 * (1 + (lam : ℂ)) ^ 2)‖ = 2 * t ^ 2 / (1 + lam) ^ 2 := by
    rw [hU1, show 2 * (1 + (lam : ℂ)) ^ 2 = ((2 * (1 + lam) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_pow, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [h1lam_pos.ne']
  have hcoef2 : ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) /
      (4 * (1 + 2 * (lam : ℂ)))‖ = t / (2 * (1 + 2 * lam)) := by
    rw [hU1, show 4 * (1 + 2 * (lam : ℂ)) = ((4 * (1 + 2 * lam) : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [h12lam_pos.ne']
    ring
  rw [ha3_eq]
  calc ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 / (2 * (1 + (lam : ℂ)) ^ 2) *
          (taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2) +
        (((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ))) *
          (taylorCoeffZero ω 2 - taylorCoeffZero ν 2)‖
      ≤ ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) ^ 2 / (2 * (1 + (lam : ℂ)) ^ 2)‖ *
          ‖taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2‖ +
        ‖(((Polynomial.Chebyshev.U ℝ 1).eval t : ℝ) : ℂ) / (4 * (1 + 2 * (lam : ℂ)))‖ *
          ‖taylorCoeffZero ω 2 - taylorCoeffZero ν 2‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    _ = (2 * t ^ 2 / (1 + lam) ^ 2) * ‖taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ν 1 ^ 2‖ +
        (t / (2 * (1 + 2 * lam))) * ‖taylorCoeffZero ω 2 - taylorCoeffZero ν 2‖ := by
        rw [hcoef1, hcoef2]
    _ ≤ (2 * t ^ 2 / (1 + lam) ^ 2) * 2 + (t / (2 * (1 + 2 * lam))) * 2 := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hsum1 (by positivity))
          (mul_le_mul_of_nonneg_left hdiff2 (by positivity))
    _ = 4 * t ^ 2 / (1 + lam) ^ 2 + t / (1 + 2 * lam) := by
        field_simp [h1lam_pos.ne', h12lam_pos.ne']
        ring

/-- **Theorem 2** (`__ahsene-Chebyshev-Tamsui.tex:258-271`), combined initial coefficient bounds
on `|a₂|` and `|a₃|` for `f ∈ H_Σ(lam, t)` away from the resonant curve
`(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 = 0`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_two_and_three_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f)
    (hden : (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 ≠ 0) :
    ‖taylorCoeffZero f 2‖ ≤
        2 * t * Real.sqrt (2 * t) / Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| ∧
      ‖taylorCoeffZero f 3‖ ≤ 4 * t ^ 2 / (1 + lam) ^ 2 + t / (1 + 2 * lam) :=
  ⟨hf.norm_taylorCoeffZero_two_le hden, hf.norm_taylorCoeffZero_three_le⟩

/-- Unconditional bi-starlike specialization (`lam = 0`) of the second-coefficient bound:
for `f ∈ H_Σ(0, t)`, `‖a₂‖ ≤ 2 * t * √(2 * t)`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_zero {t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu 0 t f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 * t * Real.sqrt (2 * t) := by
  simpa using hf.sqrt_mul_norm_taylorCoeffZero_two_le

/-- Unconditional specialization of the second-coefficient bound for `1 ≤ lam` (including the
bi-convex Chebyshev subclass `lam = 1`), where `(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 < 0`
for all `t ∈ (√2 / 2, 1]`. -/
theorem IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_of_one_le {lam t : ℝ} {f : ℂ → ℂ}
    (hf : IsChebyshevBiMocanu lam t f) (hlam1 : 1 ≤ lam) :
    ‖taylorCoeffZero f 2‖ ≤
      2 * t * Real.sqrt (2 * t) / Real.sqrt |(1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2| := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := hf.pos_right
  have ht_sq_gt : (1 / 2 : ℝ) < t ^ 2 := by
    have hsub : 0 < (t - Real.sqrt 2 / 2) * (t + Real.sqrt 2 / 2) :=
      mul_pos (sub_pos.mpr hf.mem_Ioc.1) (by positivity)
    nlinarith [hsqrt2_sq]
  have hfac : (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 =
      (1 + lam) * (1 - lam * (4 * t ^ 2 - 1)) := by ring
  have hneg : (1 + lam) ^ 2 - 4 * (lam + lam ^ 2) * t ^ 2 < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  exact hf.norm_taylorCoeffZero_two_le hneg.ne

end CoefficientBounds

end Papers.arxiv_1605_08224
