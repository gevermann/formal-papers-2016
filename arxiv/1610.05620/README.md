# Collinear Triples and Quadruples in Cartesian Products in $\mathbb{F}_p^2$

Lean 4 formalization of Giorgis Petridis's note on bounding collinear triples and quadruples in
Cartesian product sets $A \times A \subseteq \mathbb{F}_p^2$ (`arXiv:1610.05620v2`).

## Formalization Notes

The notes below record three interconnected statement discrepancies encountered while formalizing
Giorgis Petridis, *"Collinear triples and quadruples in Cartesian products in $\mathbb{F}_p^2$"*,
`arXiv:1610.05620v2` (`Col_Tri_v2.tex`). All three stem from the contribution of $1$-rich
(tangent) lines and single-point diagonal tuples outside the large-set / rich-line regime of
primary interest in the note; importantly, the headline bounds of Theorem 1 for the ordered
collinear triple and quadruple counts $T(A)$ and $Q(A)$ hold in full generality. Every item below
is accompanied by compiling odd-prime counterexamples in
`Papers/arxiv-1610.05620/Counterexamples.lean` and sharp amended theorems in
`Papers/arxiv-1610.05620/{Defs,Ingredients,MainTheorem}.lean`.

---

### 1. Diagonal Multiplicity $+ p |A|^2$ Between Point-Tuple Counts and Line-Moment Sums

- **Compiled source location (`arXiv:1610.05620v2`)**: Section 1 (`Col_Tri_v2.tex:96–101`),
  Section 3 Proposition 6 (`Col_Tri_v2.tex:264–269`), and Section 4 (`Col_Tri_v2.tex:301–343`).
- **Mathematical note**: Lines 96–97 define a collinear triple (respectively, quadruple) as an
  ordered tuple in $(A \times A)^3$ (respectively, $(A \times A)^4$) whose entries lie on a common
  line in $\mathbb{F}_p^2$, noting that each $u \in A \times A$ gives rise to $(u, u, u)$. Lines
  98–101 then write
  $$T(A) = \sum_{\text{all lines }\ell} i(\ell)^3 \qquad\text{and}\qquad Q(A) = \sum_{\text{all lines }\ell} i(\ell)^4.$$
  Every non-constant collinear tuple contains at least two distinct points and therefore lies on a
  unique affine line in $\mathbb{F}_p^2$, whereas each of the $|A|^2$ constant diagonal tuples
  $(u, u, u)$ (or $(u, u, u, u)$) lies on all $p + 1$ affine lines through $u$. Consequently, for
  every subset $A \subseteq \mathbb{F}_p$,
  $$\sum_{\text{all lines }\ell} i(\ell)^3 = T(A) + p |A|^2 \qquad\text{and}\qquad \sum_{\text{all lines }\ell} i(\ell)^4 = Q(A) + p |A|^2.$$
  This $+ p |A|^2$ shift affects Section 3 and Theorem 1 in complementary ways:
  1. In **Proposition 6** (Section 3, `Col_Tri_v2.tex:264–269`), the inequality
     $\bigl|T(A) - (|A|^6 / p + 2 |A|^4)\bigr| \le p |A|^3$ holds for all $A \subseteq \mathbb{F}_p$
     when $T(A)$ denotes $\sum_\ell i(\ell)^3$ (as expanded in the proof on line 274), whereas for
     the ordered triple count $T_{\mathrm{pts}}(A)$ at $A = \mathbb{F}_p$ one has
     $T_{\mathrm{pts}}(\mathbb{F}_p) = p^5 + p^4 - p^3$ and
     $\bigl|T_{\mathrm{pts}}(\mathbb{F}_p) - (p^5 + 2 p^4)\bigr| = p^4 + p^3 > p^4 = p |A|^3$.
  2. Conversely, in **Theorem 1** (`Col_Tri_v2.tex:158–171`), the headline bounds
     $T(A) = O(|A|^6 / p + p^{1/2} |A|^{7/2})$ and $Q(A) = O(|A|^8 / p^2 + \log(|A|) |A|^5)$ hold
     for the ordered point-tuple counts (`collinearTripleCount` for all $A$, and
     `collinearQuadrupleCount` for $2 \le |A|$), whereas the raw line-moment sums
     $\sum_\ell i(\ell)^3$ and $\sum_\ell i(\ell)^4$ satisfy $\sum_\ell i(\ell)^k \ge (p + 1)|A|^2$
     and therefore require $|A| = \Omega(p^{1/3})$ and $|A|^3 \log |A| = \Omega(p)$, respectively.
- **Lean counterexamples (`Papers/arxiv-1610.05620/Counterexamples.lean`)**:
  - `Papers.arxiv_1610_05620.lineCubeSum_ne_collinearTripleCount_of_nonempty` and
    `Papers.arxiv_1610_05620.lineFourthSum_ne_collinearQuadrupleCount_of_nonempty`
  - `Papers.arxiv_1610_05620.abs_collinearTripleCount_univ_sub_gt`
  - `Papers.arxiv_1610_05620.not_exists_const_lineCubeSum_le_unguarded` and
    `Papers.arxiv_1610_05620.not_exists_const_lineFourthSum_le_unguarded`
- **Amended Lean statements (`Defs.lean`, `Ingredients.lean`, `MainTheorem.lean`)**:
  - Exact bridge identities:
    `Papers.arxiv_1610_05620.lineCubeSum_eq_collinearTripleCount_add` and
    `Papers.arxiv_1610_05620.lineFourthSum_eq_collinearQuadrupleCount_add`.
  - Section 3 bounds (Proposition 6): `Papers.arxiv_1610_05620.abs_lineCubeSum_sub_le`
    ($\le p |A|^3$ for `lineCubeSum`) and `Papers.arxiv_1610_05620.abs_collinearTripleCount_sub_le`
    ($\le p |A|^3 + p |A|^2$ for `collinearTripleCount`).
  - Theorem 1 bounds: `Papers.arxiv_1610_05620.exists_const_collinearTripleCount_le` and
    `Papers.arxiv_1610_05620.exists_const_collinearQuadrupleCount_le` (plus line-moment
    companions `Papers.arxiv_1610_05620.exists_const_lineCubeSum_le_of_rpow_one_third` and
    `Papers.arxiv_1610_05620.exists_const_lineFourthSum_le_of_log_mul_cube_ge`).

---

### 2. Omission of $|L| < |A|^3$ (or $2$-Richness / $+ |L|$) in Theorem 2 and Cauchy–Schwarz Item 2

- **Compiled source location (`arXiv:1610.05620v2`)**: Section 2, Theorem 2
  (`Col_Tri_v2.tex:185–187`) and numbered item 2 (`Col_Tri_v2.tex:189–193`), citing S. Stevens and
  F. de Zeeuw, `arXiv:1609.06284`, Theorem 4.
- **Mathematical note**: Stevens and de Zeeuw (`arXiv:1609.06284`, Theorem 4) impose the hypothesis
  $|A| < |L| < |A|^3$ (or include an additive $+ |L|$ term). Theorem 2 omits $|A| < |L| < |A|^3$,
  and line 192 justifies allowing $|A|^3 \le |L|$ by writing
  $\mathcal{I}(A \times A, L) \le |L|^{1/2} |A|^2 \le |L|^{3/4} |A|^{5/4}$. In general, the
  Cauchy–Schwarz point–line incidence bound for $P = A \times A$ is
  $\mathcal{I}(A \times A, L) \le |L|^{1/2} |A|^2 + |L|$ rather than $|L|^{1/2} |A|^2$, because
  $1$-rich lines ($i(\ell) = 1$) contribute to $\mathcal{I}(A \times A, L)$ without contributing
  distinct point pairs. Whenever $2 \le |A| \ll p^{1/3}$ and $L$ is the pencil of $p + 1$ lines
  through a point of $A \times A$, one has $|A| |L| = |A| (p + 1) \le p^2$ and $|A|^3 \le |L|$, yet
  $\mathcal{I}(A \times A, L) \ge p + 1$ while $|L|^{3/4} |A|^{5/4} = (p + 1)^{3/4} |A|^{5/4}$.
- **Lean counterexamples (`Papers/arxiv-1610.05620/Counterexamples.lean`)**:
  - `Papers.arxiv_1610_05620.exists_counterexample_sanity_check_two` (odd prime $p$, $2 \le |A|$,
    $|A|^3 \le |L|$, $|A| |L| \le p^2$, with $|L|^{1/2} |A|^2 < \mathcal{I}(A \times A, L)$).
  - `Papers.arxiv_1610_05620.exists_arbitrarily_large_counterexample_sdz_unguarded` and
    `Papers.arxiv_1610_05620.not_exists_const_pointLineIncidences_sq_le_unguarded` (refuting
    $\mathcal{I}(A \times A, L) \le C |L|^{3/4} |A|^{5/4}$ for every $C \in \mathbb{R}$ and
    arbitrarily large $|A| \ge N$ on odd primes $p$).
- **Amended Lean statements (`Papers/arxiv-1610.05620/Ingredients.lean`)**:
  - Unrestricted $L$ with additive $+ |L|$ term:
    `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_add_card`.
  - Bounded line-count regime $|L| \le |A|^3$ (and $|L| \le C_1 |A|^5$):
    `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_card_le_pow_three` and
    `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_card_le_pow_five`.
  - $2$-rich line families ($\forall \ell \in L,\; 2 \le i(\ell)$, covering all dyadic shells with
    $M \ge 1$): `Papers.arxiv_1610_05620.exists_const_pointLineIncidences_sq_le_of_two_le` and
    `Papers.arxiv_1610_05620.pointLineIncidences_sq_le_sqrt_two_rpow_of_two_le`.
  - Item 1 (`|L| ≤ |A|`, `Col_Tri_v2.tex:191`) holds as stated:
    `Papers.arxiv_1610_05620.pointLineIncidences_sq_le_of_card_le`.

---

### 3. Omission of $1 \le M$ in Lemma 5

- **Compiled source location (`arXiv:1610.05620v2`)**: Section 2, Lemma 5 (`Col_Tri_v2.tex:229–238`).
- **Mathematical note**: Lemma 5 assumes $M \ge 2 |A|^{3/2} / p^{1/2}$ and concludes that
  $L_M = \{\ell : M < i(\ell) \le 2M\}$ satisfies $|L_M| = O(|A|^5 / M^4)$,
  $\sum_{\ell \in L_M} i(\ell)^3 = O(|A|^5 / M)$, and $\sum_{\ell \in L_M} i(\ell)^4 = O(|A|^5)$ by
  applying Theorem 2 to $L_M$. Whenever $2 \le |A| \le (p / 16)^{1/3}$, the choice $M = 1 / 2$
  satisfies $M \ge 2 |A|^{3/2} / p^{1/2}$, and $L_{1/2} = \{\ell : i(\ell) = 1\}$ consists of all
  $1$-rich tangent lines to $A \times A$, of which there are at least $p + 1 - |A|^2 = \Omega(p)$,
  exceeding any constant multiple of $|A|^5 / M^4 = 16 |A|^5$, $|A|^5 / M = 2 |A|^5$, and $|A|^5$
  as $p \to \infty$. Adding $1 \le M$ forces $i(\ell) \ge 2$ on $L_M$, so the $2$-rich version of
  Theorem 2 applies cleanly and suffices for the dyadic decomposition in Section 4 (using threshold
  $M_0 = \max(1, 2 |A|^{3/2} / p^{1/2})$).
- **Lean counterexamples (`Papers/arxiv-1610.05620/Counterexamples.lean`)**:
  - `Papers.arxiv_1610_05620.exists_arbitrarily_large_counterexample_richLineShell_unguarded`
  - `Papers.arxiv_1610_05620.not_exists_const_card_richLineShell_le_unguarded`
  - `Papers.arxiv_1610_05620.not_exists_const_sum_richLineShell_cube_le_unguarded`
  - `Papers.arxiv_1610_05620.not_exists_const_sum_richLineShell_fourth_le_unguarded`
- **Amended Lean statement (`Papers/arxiv-1610.05620/Ingredients.lean`)**:
  - `Papers.arxiv_1610_05620.exists_const_richLineShell_bounds` (under `1 ≤ M` and
    `2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M`).

---

### Routine Formalization Conventions

- **Logarithm domain guard (`2 ≤ A.card`)**: In `exists_const_collinearQuadrupleCount_le`
  (`Col_Tri_v2.tex:166–170`), `2 ≤ A.card` is made explicit per standard combinatorics convention
  so that $\log |A| \ge \log 2 > 0$; an unrestricted companion bound replacing $\log |A|$ by
  $\max(1, \log |A|)$ (`exists_const_collinearQuadrupleCount_le_max_one_log`) is also proved for
  all $A \subseteq \mathbb{F}_p$.
- **Positivity guard on division (`0 < M`)**: In Lemma 4 (`card_richLineShell_le`,
  `Col_Tri_v2.tex:214–216`), `0 < M` is stated explicitly in the divided form (automatically
  discharged whenever $A$ is nonempty in `card_richLineShell_le_of_nonempty`), alongside the
  unconditional division-free inequality `mul_card_richLineShell_le`.
- **Characteristic generality**: Although `Col_Tri_v2.tex` states standing odd-prime assumptions,
  all positive results in `Defs.lean`, `Ingredients.lean`, and `MainTheorem.lean` hold for all
  primes `[Fact p.Prime]` (including $p = 2$).

## Source & Attribution

- **Title**: *Collinear triples and quadruples in Cartesian products in $\mathbb{F}_p^2$* (arXiv
  metadata title: *Collinear triples and quadruples for Cartesian products in $\mathbb{F}_p^2$*)
- **Author(s)**: Giorgis Petridis
- **Copyright**: Copyright © 2016 Giorgis Petridis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.05620 (`arXiv:1610.05620v2`, compiled from
  `Col_Tri_v2.tex`); arXiv `math.CO` (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, proposition, and algebraic identity in `arXiv:1610.05620v2` is formalized in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
unproved external incidence assumptions: both the Bourgain–Katz–Tao planar line-moment identities
and the Stevens–de Zeeuw Cartesian-product point–line incidence theorem (derived from Rudnev's
three-dimensional point–plane incidence theorem in
`PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw`) are proved unconditionally under standard
Lean axioms.

For a prime $p$ and a finite subset $A \subseteq \mathbb{F}_p$ (`ZMod p`), the formalization models
lines in $\mathbb{F}_p^2$ as one-dimensional affine subspaces `AffineSubspace (ZMod p) (ZMod p × ZMod p)`
(`AffineSubspace.IsAffineLine`) and counts ordered collinear triples $T(A)$
(`collinearTripleCount A`) and ordered collinear quadruples $Q(A)$ (`collinearQuadrupleCount A`) in
$A \times A$, establishing the headline bounds:

$$T(A) \le C \left(\frac{|A|^6}{p} + p^{1/2} |A|^{7/2}\right), \qquad Q(A) \le C \left(\frac{|A|^8}{p^2} + \log(|A|)\, |A|^5\right) \quad (|A| \ge 2).$$

All positive theorems generalize from odd primes to arbitrary primes `[Fact p.Prime]`. Three
interconnected boundary discrepancies involving $1$-rich tangent lines and diagonal tuple
multiplicity $+ p |A|^2$ (together with odd-prime counterexamples and sharp amended formulations)
are documented in `## Formalization Notes`.

## Module Overview (`namespace Papers.arxiv_1610_05620`)

| Module | Source Coverage (`Col_Tri_v2.tex`) | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv-1610.05620/Defs.lean` | Section 1 (Eq. (1), lines 94–126) | `allLines`, `affineLineEquiv`, `lineIncidenceCount`, `collinearTriples` / `collinearTripleCount` ($T(A)$), `collinearQuadruples` / `collinearQuadrupleCount` ($Q(A)$), `lineCubeSum` / `lineFourthSum`, $+ p |A|^2$ diagonal-overcounting bridges (`lineCubeSum_eq_collinearTripleCount_add`, `lineFourthSum_eq_collinearQuadrupleCount_add`), horizontal/vertical/oblique slope decomposition (`card_obliqueSlopeSolutions_eq`), and product-of-differences Cauchy–Schwarz bound (`collinearTripleCount_eq_sum_prodDiffCount_sq`, `sum_div_card_prodDiffSupport_le_collinearTripleCount`). |
| `Papers/arxiv-1610.05620/Ingredients.lean` | Section 2 (Theorem 2, Lemma 3, Eq. (2), Lemma 4, Lemma 5, lines 180–256) & Section 3 (Proposition 6, lines 259–284) | Bourgain–Katz–Tao second-moment and variance bounds (`sum_allLines_lineIncidenceCount_sq_zmod`, `sum_allLines_lineDiscrepancy_sq_le_zmod`), Section 3 Proposition 6 third-moment discrepancy bounds (`abs_lineCubeSum_sub_le`, `abs_collinearTripleCount_sub_le`), dyadic shells `richLineShell A M` and Lemma 4 (`card_richLineShell_le`), Stevens–de Zeeuw Cartesian-product bounds (`exists_const_pointLineIncidences_sq_le_add_card`, `exists_const_pointLineIncidences_sq_le_of_card_le_pow_three`, `exists_const_pointLineIncidences_sq_le_of_two_le`), and amended Lemma 5 (`exists_const_richLineShell_bounds`). |
| `Papers/arxiv-1610.05620/MainTheorem.lean` | Theorem 1 (lines 158–171) & Section 4 (Eq. (3), Eq. (4), lines 291–344) | Three-regime decomposition (`lowRichLines`, `mediumRichLines`, `highRichLines`), `exists_const_collinearTripleCount_le`, $|A| = \Omega(p^{3/5})$ corollary `exists_const_collinearTripleCount_le_expected_of_rpow_three_fifths`, `exists_const_collinearQuadrupleCount_le`, `exists_const_collinearQuadrupleCount_le_max_one_log`, line-moment companions (`exists_const_lineCubeSum_le_of_rpow_one_third`, `exists_const_lineFourthSum_le_of_log_mul_cube_ge`), and non-degenerate witness `intendedDomain_joint_witness` on $p = 11$, $|A| = 6$. |
| `Papers/arxiv-1610.05620/Counterexamples.lean` | Statement discrepancies (`## Formalization Notes`) | Odd-prime counterexamples verifying the $+ p |A|^2$ diagonal shift (`abs_collinearTripleCount_univ_sub_gt`, `not_exists_const_lineCubeSum_le_unguarded`, `not_exists_const_lineFourthSum_le_unguarded`), $1$-rich pencil counterexamples to unguarded Theorem 2 (`exists_counterexample_sanity_check_two`, `not_exists_const_pointLineIncidences_sq_le_unguarded`), and $M = 1 / 2$ tangent-line counterexamples to unguarded Lemma 5 (`exists_arbitrarily_large_counterexample_richLineShell_unguarded`). |
