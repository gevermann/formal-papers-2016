# Chebyshev Polynomial Coefficient Bounds for a Subclass of Bi-Univalent Functions (`arXiv:1605.08224v2`)

Lean 4 (`v4.36.0`, `module` system) formalization of **Şahsene Altınkaya and Sibel Yalçın**,
*Chebyshev polynomial coefficient bounds for a subclass of bi-univalent functions*
(`arXiv:1605.08224v2`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Paper: Şahsene Altınkaya and Sibel Yalçın, *Chebyshev polynomial coefficient bounds for a subclass
of bi-univalent functions*, `arXiv:1605.08224v2`
(`__ahsene-Chebyshev-Tamsui.tex`).

### 1. Vanishing Denominator Along $(1 + \lambda)^2 = 4(\lambda + \lambda^2) t^2$ in Theorems 2 and 3

1. **Exact compiled source locations (`arXiv:1605.08224v2`)**:
   - `__ahsene-Chebyshev-Tamsui.tex`, Section 1, Definition 1,
     lines 170–173:
     > *"A function $f \in \Sigma$ is said to be in the class $H_{\Sigma}(\lambda, t)$,
     > $\lambda \geq 0$ and $t \in \left(\frac{\sqrt{2}}{2}, 1\right]$, if the following
     > subordination hold ..."*
   - `__ahsene-Chebyshev-Tamsui.tex`, Section 2, Theorem 2, lines
     258–265, and proof step from Eq. (16) (lines 350–360):
     > *"$|a_2| \leq \dfrac{2t\sqrt{2t}}{\sqrt{\left|(1+\lambda)^2 - 4(\lambda + \lambda^2)t^2\right|}}$"*
     > and
     > *"$\left[2(1+\lambda) - \dfrac{2U_2(t)}{U_1^2(t)}(1+\lambda)^2\right] a_2^2 = U_1(t)(c_2 + d_2)$."*
   - `__ahsene-Chebyshev-Tamsui.tex`, Section 3, Theorem 3, lines
     384–407, and proof lines 413–429:
     > *"$|a_3 - \mu a_2^2| \leq \dfrac{8|1 - \mu|t^3}{\left|4(1+\lambda)t^2 - (1+\lambda)^2(4t^2 - 1)\right|}$
     > for $|\mu - 1| \geq \tfrac{1}{8(1+2\lambda)}\left|\frac{(1+\lambda)^2}{t^2} - 4\lambda(1+\lambda)\right|$"*
     > and
     > *"$h(\mu) = \dfrac{U_1^2(t)(1-\mu)}{2\left[(1+\lambda)U_1^2(t) - U_2(t)(1+\lambda)^2\right]}$."*

2. **Mathematical explanation of the statement discrepancy**:
   Substituting $U_1(t) = 2t$ and $U_2(t) = 4t^2 - 1$ gives the exact algebraic identity
   $$4(1 + \lambda)t^2 - (1 + \lambda)^2(4t^2 - 1)
   = (1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2
   = (1 + \lambda)\bigl(1 - \lambda(4t^2 - 1)\bigr).$$
   For every $t \in \left(\frac{\sqrt{2}}{2}, 1\right]$, one has $t^2 \in \left(\frac{1}{2}, 1\right]$
   and hence $4t^2 - 1 \in (1, 3]$. Consequently, the parameter choice
   $$\lambda_*(t) = \frac{1}{4t^2 - 1} \in \left[\frac{1}{3}, 1\right)$$
   lies strictly inside the parameter domain $\lambda \ge 0$, $t \in \left(\frac{\sqrt{2}}{2}, 1\right]$
   of Definition 1 (for example, $(t, \lambda) = \left(1, \frac{1}{3}\right)$). Along the curve
   $\lambda = \lambda_*(t)$:
   - In Eq. (16) (line 351), the scalar coefficient
     $2(1 + \lambda) - \frac{2 U_2(t)}{U_1^2(t)}(1 + \lambda)^2 = \frac{(1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2}{2t^2}$
     multiplying $a_2^2$ vanishes identically, so Eq. (16) reduces to
     $0 \cdot a_2^2 = U_1(t)(c_2 + d_2)$ (i.e. $c_2 = -d_2$) and cannot be divided through to isolate
     $a_2^2$ or to form the real quotient in Theorem 2's $|a_2|$ bound.
   - In Theorem 3 (lines 396–405 and 414–429), the threshold
     $\frac{1}{8(1 + 2\lambda)}\left|\frac{(1 + \lambda)^2}{t^2} - 4\lambda(1 + \lambda)\right|$
     equals $0$ at $\lambda = \lambda_*(t)$, so every real $\mu \neq 1$ satisfies
     $|\mu - 1| > 0$ and falls strictly into the second branch of Theorem 3, where the real
     denominators of $h(\mu)$ and
     $\frac{8|1 - \mu|t^3}{|4(1 + \lambda)t^2 - (1 + \lambda)^2(4t^2 - 1)|}$ vanish while the
     numerator $8|1 - \mu|t^3$ is strictly positive.
   - At the same time, the function class $H_\Sigma(\lambda_*(t), t)$ contains non-trivial
     bi-univalent functions with nonzero second and Fekete–Szegő functionals: since
     $1 + \lambda_*(t) < 2$, the Möbius map
     $$f(z) = \frac{z}{1 - \frac{1}{8} z} \in \Sigma$$
     satisfies $(1 + \lambda_*(t)) \cdot \frac{1}{8} \le \frac{1}{4}$, belongs to
     $H_\Sigma(\lambda_*(t), t)$, and has $a_2(f) = \frac{1}{8} \neq 0$ and
     $a_3(f) - \mu a_2(f)^2 = \frac{1 - \mu}{64} \neq 0$ for every $\mu \neq 1$.
   - By contrast, Theorem 2's $|a_3|$ bound (lines 268–270), Theorem 3's first branch
     (lines 395–398, where the threshold inequality forces $\mu = 1$ on $\lambda = \lambda_*(t)$),
     and Corollary 4 (lines 443–448) do not divide by $(1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2$
     and hold unconditionally across the entire parameter domain $\lambda \ge 0$,
     $t \in \left(\frac{\sqrt{2}}{2}, 1\right]$.

3. **Compiling witnesses on genuine carriers in Lean**:
   - `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero`
     (`Papers/arxiv_1605_08224/CoefficientBounds.lean`): proves that for every
     $t \in (\sqrt{2}/2, 1]$, $\lambda = 1 / (4t^2 - 1) \in [1/3, 1)$ satisfies
     $(1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2 = 0$ while $H_\Sigma(\lambda, t)$ admits an
     explicit member $f$ with $a_2(f) \neq 0$.
   - `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_feketeSzego` and
     `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_one_third_one`
     (`Papers/arxiv_1605_08224/FeketeSzego.lean`): prove simultaneous vanishing of
     $(1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2$,
     $4(1 + \lambda)t^2 - (1 + \lambda)^2(4t^2 - 1)$, and
     $2(1 + \lambda) - \frac{2 U_2(t)}{U_1(t)^2}(1 + \lambda)^2$ along $\lambda = 1 / (4t^2 - 1)$
     (and concretely at $\lambda = 1/3$, $t = 1$), while $f(z) = z / (1 - z / 8) \in H_\Sigma(\lambda, t)$
     satisfies $a_2(f) \neq 0$ and, for every $\mu \neq 1$, strict second-branch membership together
     with $a_3(f) - \mu a_2(f)^2 \neq 0$.

4. **Amended and unconditional Lean theorems**:
   - **Theorem 2 (`Papers/arxiv_1605_08224/CoefficientBounds.lean`)**:
     - Unconditional cleared-denominator bounds (valid for all $\lambda \ge 0$ and
       $t \in (\sqrt{2}/2, 1]$):
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le` and
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le`.
     - Unconditional first-order bound from Eq. (9) ($|a_2| \le 2t / (1 + \lambda)$,
       valid on the resonant curve as well):
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add`.
     - Unconditional $|a_3|$ bound:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le`.
     - Divided $|a_2|$ and combined bounds under explicit nonvanishing
       $(1 + \lambda)^2 - 4(\lambda + \lambda^2)t^2 \neq 0$:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le` and
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_and_three_le`,
       together with unconditional specializations at $\lambda = 0$
       (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_zero`) and
       $\lambda \ge 1$
       (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_of_one_le`).
   - **Theorem 3 and Corollary 4 (`Papers/arxiv_1605_08224/FeketeSzego.lean`)**:
     - Unconditional Corollary 4 ($\mu = 1$):
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le`.
     - Unconditional first branch of Theorem 3:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le`.
     - Unconditional cleared-denominator second branch of Theorem 3:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge`.
     - Unconditional first-order Fekete–Szegő bound across all $\mu \in \mathbb{C}$:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq`.
     - Divided second-branch and combined piecewise/`max` bounds under explicit nonvanishing
       $4(1 + \lambda)t^2 - (1 + \lambda)^2(4t^2 - 1) \neq 0$:
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_ge`,
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le`, and
       `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_max`, together with
       unconditional specializations at $\lambda = 0$
       (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_zero`) and
       $\lambda \ge 1$
       (`Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_one_le`).

## Source & Attribution

- **Title**: *Chebyshev polynomial coefficient bounds for a subclass of bi-univalent functions*
- **Authors / Creators**: Şahsene Altınkaya and Sibel Yalçın (Department of Mathematics, Faculty of
  Arts and Science, Uludağ University, Bursa, Turkey)
- **Source**: `arXiv:1605.08224v2` — https://arxiv.org/abs/1605.08224
  (`__ahsene-Chebyshev-Tamsui.tex`)
- **Copyright**: Copyright © 2016–2017 Şahsene Altınkaya and Sibel Yalçın, retained under CC BY 4.0.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5
  (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0`.
- **Modification / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1605_08224/`,
  together with `README.md`, are an AI-generated formal mathematical adaptation modified from the
  `arXiv:1605.08224v2` LaTeX preprint.
- **Non-Endorsement Notice**: Nothing in this adaptation implies that the original authors or
  licensors endorse this formalization or its use.

## Mathematical Scope

All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) across `Papers.arxiv_1605_08224.*`, covering every definition, generating-function
identity, subordination equation, coefficient bound, proof identity, and corollary in Sections 1–3
of `arXiv:1605.08224v2`:

- Analytic, schlicht, and bi-univalent function classes $\mathcal{A}$, $\mathcal{S}$, and
  $\Sigma$ on the open unit disc `Metric.ball (0 : ℂ) 1` (`Complex.IsNormalizedAnalytic`,
  `Complex.IsSchlicht`, `Complex.IsBiUnivalent`), Koebe's one-quarter radius and fourth-order
  inverse Taylor expansion, Mocanu's $\lambda$-convex operator (`Complex.mocanuOp`), and
  Chebyshev polynomials $T_n$, $U_n$ (`Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`).
- Rational generating functions $H(z, t) = 1 / (1 - 2 t z + z^2)$
  (`Papers.arxiv_1605_08224.chebyshevGenU`) and $(1 - t z) / (1 - 2 t z + z^2)$
  (`Papers.arxiv_1605_08224.chebyshevGenT`), convergent Chebyshev Maclaurin expansions, derivative
  and recurrence identities, and Schwarz-map subordination lifting.
- Definition 1 ($H_\Sigma(\lambda, t)$, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu`), explicit
  non-degenerate Möbius inhabitants $z \mapsto z / (1 - c z)$ across all $\lambda \ge 0$ and
  $t \in (\sqrt{2}/2, 1]$, Theorem 2 ($|a_2|$ and $|a_3|$ bounds), Theorem 3 (Fekete–Szegő
  inequalities for $|a_3 - \mu a_2^2|$), and Corollary 4 ($|a_3 - a_2^2| \le t / (1 + 2\lambda)$).
- Along the interior parameter curve $(1 + \lambda)^2 = 4(\lambda + \lambda^2) t^2$
  (equivalently $\lambda = 1 / (4 t^2 - 1) \in [1/3, 1)$ for $t \in (\sqrt{2}/2, 1]$), the
  polynomial denominator in Theorem 2's $|a_2|$ quotient bound and in Theorem 3's second branch
  vanishes while $H_\Sigma(\lambda, t)$ contains Möbius functions with $a_2 \neq 0$ and
  $a_3 - \mu a_2^2 \neq 0$ ($\mu \neq 1$). Both the unconditional cleared-denominator /
  first-order / $\lambda = 0$ / $\lambda \ge 1$ bounds and the divided bounds under explicit
  denominator nonvanishing are formalized; see `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1605_08224/ChebyshevGenerating.lean` | Section 1 Chebyshev polynomial identities ($U_3$, inverse-cosine radical formula, $\frac{d}{dt} T_n(t) = n U_{n-1}(t)$), rational generating functions $H(z, t)$ and $(1 - t z) / (1 - 2 t z + z^2)$, convergent Chebyshev Maclaurin series and Taylor coefficients on `Metric.ball (0 : ℂ) 1`, subordinated Schwarz-map Taylor expansions, and holomorphic square-root Schwarz lifting. |
| `Papers/arxiv_1605_08224/CoefficientBounds.lean` | Section 1 Eq. (1) Maclaurin series, Definition 1 ($H_\Sigma(\lambda, t)$ via `Papers.arxiv_1605_08224.IsChebyshevBiMocanu`), canonical-inverse independence and involution symmetry, explicit Möbius membership and Koebe separation, Section 2 Eqs. (5)–(17) Schwarz-map coefficient system, and Theorem 2 bounds on $\|a_2\|$ and $\|a_3\|$. |
| `Papers/arxiv_1605_08224/FeketeSzego.lean` | Section 3 Fekete–Szegő weight $h(\mu)$ (`Papers.arxiv_1605_08224.chebyshevFeketeWeight`), unconditional Corollary 4 ($\|a_3 - a_2^2\| \le t / (1 + 2\lambda)$), Schwarz-map Fekete–Szegő representations, Theorem 3 piecewise/`max`/cleared-denominator/first-order Fekete–Szegő inequalities, $\lambda = 0$ and $\lambda \ge 1$ specializations, and resonant/non-resonant witnesses. |

## Source-to-Lean Correspondence

| Source item (`__ahsene-Chebyshev-Tamsui.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, lines 70–83 (Eq. (1)): normalized analytic class $\mathcal{A}$ on $D = B(0, 1)$ and $f(z) = z + \sum_{n=2}^\infty a_n z^n$ | `PaperLib` (`BiUnivalent.lean`), `CoefficientBounds.lean` | `Complex.IsNormalizedAnalytic`, `Complex.IsNormalizedAnalytic.taylorCoeffZero_eq_zero`, `Complex.IsNormalizedAnalytic.taylorCoeffZero_eq_one`, `Papers.arxiv_1605_08224.hasSum_taylorCoeffZero_add_two`, `Papers.arxiv_1605_08224.eq_add_tsum_taylorCoeffZero_add_two` |
| Section 1, lines 84–102: univalent class $\mathcal{S}$, Koebe one-quarter radius $r_0(f) \ge 1/4$, $f^{-1}(f(z)) = z$, $f(f^{-1}(w)) = w$, and inverse Taylor coefficients up to $w^4$ | `PaperLib` (`BiUnivalent.lean`) | `Complex.IsSchlicht`, `Complex.quarter_le_koebeRadius_of_isSchlicht`, `Complex.IsSchlicht.leftInvOn_invFunOn_ball`, `Complex.IsSchlicht.rightInvOn_invFunOn_ball_koebeRadius`, `Complex.IsSchlicht.rightInvOn_invFunOn_ball_quarter`, `Complex.IsSchlicht.hasSum_invFunOn_ball_quarter`, `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_two`, `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_three`, `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_four` |
| Section 1, lines 104–106: bi-univalent class $\Sigma$, canonical inverse $g = f^{-1}$, Möbius membership, and non-membership of the Koebe function | `PaperLib` (`BiUnivalent.lean`) | `Complex.IsBiUnivalent`, `Complex.biUnivalentInv`, `Complex.IsBiUnivalent.isBiUnivalent_biUnivalentInv`, `Complex.IsBiUnivalent.eqOn_biUnivalentInv`, `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_two`, `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_three`, `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_four`, `Complex.isBiUnivalent_div_one_sub_mul`, `Complex.not_isBiUnivalent_koebeFun` |
| Section 1, lines 140–168: $T_n(\cos\theta) = \cos(n\theta)$, $U_n(\cos\theta) = \sin((n+1)\theta)/\sin\theta$, Schwarz maps, and subordination $f \prec g$ | `PaperLib` (`ChebyshevII.lean`, `Subordination.lean`) | `Polynomial.Chebyshev.T_real_cos`, `Polynomial.Chebyshev.U_real_cos`, `Polynomial.Chebyshev.U_real_cos_eq_div`, `Complex.IsSchwarzMap`, `Complex.IsSubordinate` |
| Definition 1, lines 170–188 (Eqs. (2)–(3)): function class $H_\Sigma(\lambda, t)$ ($\lambda \ge 0$, $t \in (\sqrt{2}/2, 1]$) and Mocanu combination operator | `PaperLib` (`BiUnivalent.lean`), `ChebyshevGenerating.lean`, `CoefficientBounds.lean` | `Complex.mocanuOp`, `Papers.arxiv_1605_08224.chebyshevGenU`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu`, `Papers.arxiv_1605_08224.isChebyshevBiMocanu_def`, `Papers.arxiv_1605_08224.isChebyshevBiMocanu_iff`, `Papers.arxiv_1605_08224.isChebyshevBiMocanu_iff_exists_localInverse`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.congr`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.biUnivalentInv`, `Papers.arxiv_1605_08224.isChebyshevBiMocanu_div_one_sub_mul`, `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_taylorCoeffZero_ne_zero`, `Papers.arxiv_1605_08224.not_isChebyshevBiMocanu_koebeFun` |
| Section 1, lines 190–230 (Eq. (4)): trigonometric and Chebyshev-II series of $H(z, t)$, $U_{n-1}(t) = \sin(n\arccos t)/\sqrt{1 - t^2}$, recurrence, and $U_1, U_2, U_3$ | `ChebyshevGenerating.lean` | `Papers.arxiv_1605_08224.hasSum_chebyshevGenU`, `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_sin_div_sin`, `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_sin_div_sin_of_mem_Ioo`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_one`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_two`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_three`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_cos_one`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_cos_two`, `Papers.arxiv_1605_08224.chebyshev_U_three`, `Papers.arxiv_1605_08224.chebyshev_U_sub_one_eval_eq_sin_arccos_div_sqrt` |
| Section 1, lines 231–247: Chebyshev-I generating series $\sum_{n=0}^\infty T_n(t) z^n = (1 - t z)/(1 - 2 t z + z^2)$ and derivative/algebraic relations between $T_n$ and $U_n$ | `ChebyshevGenerating.lean` | `Papers.arxiv_1605_08224.chebyshevGenT`, `Papers.arxiv_1605_08224.hasSum_chebyshevGenT`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenT`, `Papers.arxiv_1605_08224.chebyshevGenT_eq_mul_chebyshevGenU`, `Papers.arxiv_1605_08224.hasDerivAt_chebyshev_T_eval`, `Papers.arxiv_1605_08224.deriv_chebyshev_T_eval`, `Polynomial.Chebyshev.T_eq_U_sub_X_mul_U`, `Polynomial.Chebyshev.two_mul_T_eq_U_sub_U` |
| Section 2, lines 273–373 (Eqs. (5)–(17)): subordinated Chebyshev series and Schwarz-map Taylor coefficient relations for $f, f^{-1} \in H_\Sigma(\lambda, t)$ | `ChebyshevGenerating.lean`, `CoefficientBounds.lean` | `Papers.arxiv_1605_08224.hasSum_chebyshevGenU_comp_isSchwarzMap`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_comp_one`, `Papers.arxiv_1605_08224.taylorCoeffZero_chebyshevGenU_comp_two`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.exists_isSchwarzMap_subordinate`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.exists_isSchwarzMap_derived` |
| Theorem 2, lines 258–271: bounds on $\lvert a_2 \rvert$ and $\lvert a_3 \rvert$ for $f \in H_\Sigma(\lambda, t)$ (see `## Formalization Notes` for $(1 + \lambda)^2 = 4(\lambda + \lambda^2) t^2$) | `CoefficientBounds.lean` | `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_taylorCoeffZero_two_sq_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.sqrt_mul_norm_taylorCoeffZero_two_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_div_one_add`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_and_three_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_zero`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_two_le_of_one_le`, `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_taylorCoeffZero_two_ne_zero` |
| Section 3, lines 411–440: auxiliary weight $h(\mu)$ and Schwarz-map representations of $a_3 - \mu a_2^2$ | `FeketeSzego.lean` | `Papers.arxiv_1605_08224.chebyshevFeketeWeight`, `Papers.arxiv_1605_08224.chebyshevFeketeDenom_eq`, `Papers.arxiv_1605_08224.chebyshevFeketeWeight_eq_div`, `Papers.arxiv_1605_08224.abs_chebyshevFeketeWeight_le_iff`, `Papers.arxiv_1605_08224.abs_chebyshevFeketeWeight_ge_iff`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.exists_isSchwarzMap_feketeSzego_eq`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_chebyshevFeketeWeight_ge` |
| Theorem 3, lines 384–408: piecewise Fekete–Szegő inequality for $\lvert a_3 - \mu a_2^2 \rvert$ on $H_\Sigma(\lambda, t)$ (see `## Formalization Notes` for $4(1 + \lambda)t^2 = (1 + \lambda)^2(4t^2 - 1)$) | `FeketeSzego.lean` | `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.abs_mul_norm_feketeSzego_le_of_abs_sub_one_ge`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_abs_sub_one_ge`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_max`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_add_div_sq`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_zero`, `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_feketeSzego_le_of_one_le`, `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_resonant_feketeSzego`, `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_one_third_one`, `Papers.arxiv_1605_08224.exists_isChebyshevBiMocanu_joint_nonresonant_witness` |
| Corollary 4, lines 443–448: unconditional $\mu = 1$ Fekete–Szegő inequality $\lvert a_3 - a_2^2 \rvert \le t / (1 + 2\lambda)$ for $f \in H_\Sigma(\lambda, t)$ | `FeketeSzego.lean` | `Papers.arxiv_1605_08224.IsChebyshevBiMocanu.norm_taylorCoeffZero_three_sub_sq_le` |
