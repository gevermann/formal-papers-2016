# Generalization of Sylow's Theorem (`arXiv:1608.08813v1`)

Lean 4 formalization of R. Andreev's English translation of F. G. Frobenius's 1895 paper
*Verallgemeinerung des Sylow'schen Satzes* (*Sitzungsberichte der Königlich Preußischen Akademie
der Wissenschaften zu Berlin*, 1895, pp. 981–993), verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled definitions, intermediate lemmas, equations, propositions, and theorems in
`main.tex` (`arXiv:1608.08813v1`, R. Andreev's English translation of F. G. Frobenius's
*Verallgemeinerung des Sylow'schen Satzes*) formalize faithfully under the paper's standing
assumptions.

## Source & Attribution

- **Title**: *A translation of "Verallgemeinerung des Sylow'schen Satzes" by F. G. Frobenius*
- **Author(s)**: R. Andreev
- **Copyright**: Copyright © 2016 R. Andreev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.08813 (`arXiv:1608.08813v1`); DOI: https://doi.org/10.3931/e-rara-18880; arXiv math.HO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, intermediate lemmas, equations, propositions, and
theorems in the Introduction and Sections 1–5 of `main.tex` (`arXiv:1608.08813v1`) inside
`namespace Papers.arxiv_1608_08813`, proved unconditionally under standard Lean axioms without
additional axioms or `sorry`:

1. **Prime-power groups and normal subgroups (§ 1)**: central elements and normal subgroups of
   order $p$ in a nontrivial finite $p$-group (Theorem I), existence of a chief series of normal
   subgroups of orders $1, p, \dots, p^\lambda$ (§ 1), normality of subgroups of order
   $p^{\lambda - 1}$ (Theorem II), centrality of normal subgroups of order $p$ via all three of
   Frobenius's proofs (Theorem III), elementwise commutativity of disjoint or coprime-order
   mutually normalizing subgroups (Theorem IV), and central elements of order $p$ inside every
   nontrivial normal subgroup of a finite $p$-group (Theorem V).
2. **Solutions of $x^n = 1$ and complex powers (Introduction & § 2)**: unique commuting
   factorization $c = x y$ for coprime orders (Theorem I), divisibility
   $n \mid |\{x \in H : x^n = 1\}|$ for $n \mid |H|$ (Theorem II) and
   $\gcd(g, |H|) \mid |\{x \in H : x^g = 1\}|$ (Introduction), characteristic closure of
   $\{x \in H : x^n = 1\}$ with order divisible by $n$ (Theorem III), eventual periodicity of
   complex powers $R^k$ with unique subgroup $R^t$ and stabilization $R^r = \langle R \rangle$
   when $1 \in R$ (§ 2), and elementwise commutativity together with the exact product bijection
   $\{x : x^r = 1\} \times \{y : y^s = 1\} \to \{z : z^{r s} = 1\}$ when the counts equal $r$
   and $s$ for coprime $r, s \mid |H|$ (Theorem IV).
3. **Cauchy's theorem and subgroups of order $p^\kappa$ (Introduction, § 3 & § 4)**: Cauchy's
   count $m p - 1$ (and $(p - 1)(n p + 1)$ in the Introduction) and existence of elements of
   order $p$ (§ 3), existence and one-step nesting of subgroups of every prime-power order
   $p^\kappa \mid |H|$ (§ 3), congruence to $1$ modulo $p$ for the number of subgroups of
   order $p$ (Equation `(1.)`), incidence double counting and congruence modulo $p$ for
   order-$p^{\kappa + 1}$ overgroups (Equations `(4.)` and `(5.)`), the Section 4 Lemma on
   order-$p^{\lambda - 1}$ subgroups, and congruence to $1$ modulo $p$ for the number of
   subgroups of order $p^\kappa$ (Theorem I) and for the number of subgroups of order $p^\kappa$
   containing a fixed subgroup of order $p^\vartheta$ with $\vartheta \le \kappa$ (Theorem II),
   together with Sylow conjugacy and divisibility for $\kappa = \lambda$ and a counterexample
   for $\kappa < \lambda$ on `DihedralGroup 4` of order $8$.
4. **Normal $p$-subgroups, first- and second-kind subgroups, and Sylow conjugacy (§ 5)**:
   Frobenius's second proof of the Section 4 Lemma (Equations `(1.)`–`(3.)`), cyclicity of a
   finite $p$-group iff it has a unique subgroup of order $p^{\lambda - 1}$, congruence to $1$
   modulo $p$ for normal subgroups of order $p^\kappa$ in a finite $p$-group (Theorem I),
   classification of $p$-subgroups into subgroups of the first and second kind, congruence to
   $1$ modulo $p$ for subgroups of order $p^\kappa$ inside $G \trianglelefteq H$ that are normal
   in $H$ (Theorem II, Equation `(4.)`, and direct inductive proof), the Sylow intersection
   congruence modulo $p^{\lambda - \delta}$ and Equation `(7.)`, normalizer conjugacy for normal
   subgroups of a Sylow $p$-subgroup (Theorem III), the bijection between $N_H(P)$-conjugacy
   classes of normal subgroups of $P$ and $H$-conjugacy classes of first-kind subgroups of $H$,
   and an explicit witness on `Equiv.Perm (Fin 4)`.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_1608_08813.*`) |
|:--- |:--- |:--- |
| [`PGroupNormal.lean`](Papers/arxiv_1608_08813/PGroupNormal.lean) | § 1 (`main.tex:195-537`, Thms I–V) | `exists_mem_center_orderOf_eq_prime`, `exists_normal_subgroup_card_eq_prime`, `exists_normal_chain_of_card_eq_prime_pow`, `normal_of_card_eq_prime_pow_sub_one`, `commute_of_coprime_card_of_le_normalizer`, `normal_prime_le_center`, `exists_mem_inf_center_orderOf_eq_prime` |
| [`PowerSolutions.lean`](Papers/arxiv_1608_08813/PowerSolutions.lean) | Intro & § 2 (`main.tex:117-190, 540-956`, Thms I–II) | `existsUnique_mul_of_orderOf_eq_mul`, `existsUnique_mul_of_orderOf_dvd_mul`, `pow_pred_dvd_natCard_diff_powSolSet`, `coprime_part_dvd_natCard_diff_powSolSet`, `dvd_natCard_powSolSet`, `gcd_natCard_dvd_natCard_powSolSet` |
| [`ComplexPowers.lean`](Papers/arxiv_1608_08813/ComplexPowers.lean) | § 2 (`main.tex:959-1153`, Thms III–IV) | `characteristic_closure_powSolSet`, `exists_periodic_setPow_and_unique_subgroup`, `pow_eq_closure_of_one_mem`, `commute_and_natCard_powSolSet_mul_of_exact` |
| [`SylowCounting.lean`](Papers/arxiv_1608_08813/SylowCounting.lean) | Intro, § 3 & § 4 (`main.tex:132-174, 1156-1470`, Thms I–II) | `exists_pos_mul_sub_one_eq_natCard_orderSlice_prime`, `exists_orderOf_eq_prime`, `exists_subgroup_card_prime_pow`, `natCard_subgroup_le_card_eq_prime_pow_succ_modEq_one`, `natCard_subgroup_card_eq_prime_pow_modEq_one`, `natCard_subgroup_le_card_eq_prime_pow_modEq_one`, `sylow_conj_and_card_dvd_of_highest_prime_pow`, `dihedralGroup_four_counterexample_kappa_lt_lambda` |
| [`NormalPSubgroups.lean`](Papers/arxiv_1608_08813/NormalPSubgroups.lean) | § 5 (`main.tex:1475-1845`, Thms I–II, Eq. `(4.)`) | `natCard_subgroup_card_eq_prime_pow_sub_one_modEq_one_alt`, `natCard_subgroup_pow_sub_one_eq_one_iff_isCyclic`, `IsFirstKind`, `IsSecondKind`, `dvd_natCard_secondKind`, `natCard_normal_subgroup_card_eq_prime_pow_modEq_one`, `natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one`, `natCard_normal_prime_le_normal_modEq_one`, `natCard_normal_subgroup_le_card_eq_prime_pow_modEq_one_direct` |
| [`SylowConjugacy.lean`](Papers/arxiv_1608_08813/SylowConjugacy.lean) | § 5 (`main.tex:1854-2119`, Eq. `(7.)`, Thm III) | `natCard_sylow_modEq_one_pow_sub`, `natCard_orbit_conjAct_modEq_normalizer_sylow`, `conj_in_normalizer_of_conj_of_normal_sylow`, `normalSylowOrbitEquivFirstKindOrbit`, `natCard_normalSylowOrbits_eq_natCard_firstKindOrbits`, `perm_fin_four_sylow_witness` |

## Verification

```bash
lake build --no-ansi -q \
  Papers.arxiv_1608_08813.PGroupNormal \
  Papers.arxiv_1608_08813.PowerSolutions \
  Papers.arxiv_1608_08813.ComplexPowers \
  Papers.arxiv_1608_08813.SylowCounting \
  Papers.arxiv_1608_08813.NormalPSubgroups \
  Papers.arxiv_1608_08813.SylowConjugacy
lake exe runLinter --no-build \
  Papers.arxiv_1608_08813.PGroupNormal \
  Papers.arxiv_1608_08813.PowerSolutions \
  Papers.arxiv_1608_08813.ComplexPowers \
  Papers.arxiv_1608_08813.SylowCounting \
  Papers.arxiv_1608_08813.NormalPSubgroups \
  Papers.arxiv_1608_08813.SylowConjugacy
lake exe module-system \
  Papers.arxiv_1608_08813.PGroupNormal \
  Papers.arxiv_1608_08813.PowerSolutions \
  Papers.arxiv_1608_08813.ComplexPowers \
  Papers.arxiv_1608_08813.SylowCounting \
  Papers.arxiv_1608_08813.NormalPSubgroups \
  Papers.arxiv_1608_08813.SylowConjugacy
lake exe axioms --module \
  Papers.arxiv_1608_08813.PGroupNormal \
  Papers.arxiv_1608_08813.PowerSolutions \
  Papers.arxiv_1608_08813.ComplexPowers \
  Papers.arxiv_1608_08813.SylowCounting \
  Papers.arxiv_1608_08813.NormalPSubgroups \
  Papers.arxiv_1608_08813.SylowConjugacy
```
