# Formalization of arXiv:1610.03172v2 — *Pinned algebraic distances determined by Cartesian products in $\mathbb{F}_p^2$*

- **Paper**: Giorgis Petridis, *Pinned algebraic distances determined by Cartesian products in $\mathbb{F}_p^2$*, *Proceedings of the American Mathematical Society* 145(11), 4639–4645, 2017 ([arXiv:1610.03172v2](https://arxiv.org/abs/1610.03172v2), `arXiv:1610.03172v2`)
- **Source**: `Cart_Dist.tex`
- **Lean namespace**: `Papers.arxiv_1610_03172` (top-level module `Papers.arxiv_1610_03172.CartesianDistances`)
- **Axioms**: Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`); `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All main statements (Theorem 1.1, Theorem 2.1, Lemma 3.1, and the Section 4 `Claim`) in Giorgis Petridis, *Pinned algebraic distances determined by Cartesian products in $\mathbb{F}_p^2$* (`arXiv:1610.03172v2`, `Cart_Dist.tex`) hold as stated (making routine nonemptiness assumptions $A \neq \emptyset$ and $E \neq \emptyset$ explicit where existential points $a, b \in A$ or $u \in E$ are asserted).

Two minor algebraic expression discrepancies in a prose remark and an intermediate proof step of `Cart_Dist.tex` (`arXiv:1610.03172v2`) were identified during formalization; neither affects any main bound or theorem statement:

### 1. Section 4, Coordinate Expansion and Second Step (`Cart_Dist.tex`, lines 237–259)

- **Compiled source (`arXiv:1610.03172v2`, lines 237, 239, 243, 249, 253, 259)**:
  In the proof of the Section 4 `Claim`, expanding $(u_1 - v_1)^2 + (u_2 - v_2)^2 = (u_1 - w_1)^2 + (u_2 - w_2)^2$ on line 237 writes $+ (v_2^2 - w_2^2)$ in place of $- (v_2^2 - w_2^2) = w_2^2 - v_2^2$ (propagating a sign into $2 u_2 = -v_2 - w_2$ on line 239 and the third coordinate $1$ of the plane normal on lines 243 and 253). After restricting to $v_1 \neq w_1$ and $v_2 \neq w_2$ on lines 241–244, the First step writes
  $$P = \{ (2 u_1, v_2 - w_2, v_2^2 - w_2^2) : u_1, v_2, w_2 \in A \}$$
  and
  $$\Pi = \{ \{ x \in \mathbb{F}_q^2 : x \cdot (v_1 - w_1, 2 u_2, 1) = v_1^2 - w_1^2 \} : u_2, v_1, w_1 \in A \}$$
  (with a minor typographical `\Fq^2` for `\F^3` on line 253 and the standing conditions $v_2 \neq w_2$, $v_1 \neq w_1$ recalled on lines 255, 257, and 263), and the Second step (line 259) states:
  $$|P| = |\Pi| = |A|^3 - 2|A|^2 + |A| \le |A|^3.$$
- **Note**:
  1. Expanding $(u_1 - v_1)^2 + (u_2 - v_2)^2 = (u_1 - w_1)^2 + (u_2 - w_2)^2$ yields
     $$2 u_1 (v_1 - w_1) + 2 u_2 (v_2 - w_2) - (v_2^2 - w_2^2) = v_1^2 - w_1^2,$$
     giving $2 u_2 = v_2 + w_2$ when $v_1 = w_1$ and $v_2 \neq w_2$, and plane normal $(v_1 - w_1, 2 u_2, -1)$. For example, over $\mathbb{F}_3$ with $u = (0, 1)$, $v = (0, 2)$, $w = (0, 0)$, one has $\|u - v\| = \|u - w\| = 1$ and $2 u_2 = v_2 + w_2$, while the printed $+ (v_2^2 - w_2^2)$ equation, $2 u_2 = -v_2 - w_2$, and the $+1$-normal dot product all fail.
  2. There are $|A|$ choices for $u_1 \in A$ and $|A|(|A| - 1) = |A|^2 - |A|$ off-diagonal pairs $(v_2, w_2) \in A^2$ with $v_2 \neq w_2$, all mapping to distinct points in $\mathbb{F}_p^3$ when $p \neq 2$. Hence the exact cardinality of $P$ (and symmetrically $\Pi$) is
     $$|P| = |\Pi| = |A|(|A| - 1)|A| = |A|^3 - |A|^2,$$
     rather than $|A|(|A| - 1)^2 = |A|^3 - 2|A|^2 + |A|$. (If the diagonal $v_2 = w_2$ were included literally as written on line 249, all $|A|$ pairs with $v_2 = w_2$ for a fixed $u_1$ collapse to $(2 u_1, 0, 0)$, giving $|A|^3 - |A|^2 + |A|$ points.) For instance, over $\mathbb{F}_3$ ($p = 3$ odd prime) with $A = \{0, 1\}$ ($|A| = 2$), $|P| = |\Pi| = 4$ (and $6$ if $v_2 = w_2$ is included), whereas $|A|^3 - 2|A|^2 + |A| = 2$.
  The degenerate-triple bound $\le 4 |A|^4$ and the upper bound $|P| = |\Pi| \le |A|^3$ used in the Third and Fifth steps hold unchanged.
- **Lean counterexamples and exact identities** (all inside `namespace Papers.arxiv_1610_03172`):
  - Exact coordinate and dot-product identities: `planarNormSq_sub_eq_iff_coord` and `planarNormSq_sub_eq_iff_tripleDot` (`Papers/arxiv_1610_03172/PointPlaneReduction.lean`).
  - Sign counterexample on $\mathbb{F}_3$: `coord_sign_zmod3_counterexample` (`Papers/arxiv_1610_03172/CartesianDistances.lean`).
  - Cardinality counterexample on $\mathbb{F}_3$, $A = \{0, 1\}$: `card_cartesianPointSet_zmod3_counterexample` (`Papers/arxiv_1610_03172/CartesianDistances.lean`).
  - Exact off-diagonal cardinalities $|P| = |\Pi| = |A|^3 - |A|^2 \le |A|^3$: `card_cartesianPointSet`, `card_cartesianPlaneSet`, and `card_cartesianPointSet_le_cube` (`Papers/arxiv_1610_03172/PointPlaneReduction.lean`).

### 2. Section 3, Post-Proof Subfield Remark (`Cart_Dist.tex`, line 208)

- **Compiled source (`arXiv:1610.03172v2`, line 208)**:
  Immediately after the proof of Lemma 3.1, line 208 remarks:
  *"Note here that if $E$ is an isotropic line, then $N = |E|^3$; and if $E = F \times F$ is the Cartesian product of a subfield $F$, then $N = |F|^{5/2}$."*
- **Note**:
  For a finite subfield $F \subseteq \mathbb{F}_q$ of odd characteristic and $E = F \times F$ (so $|E| = |F|^2$), each center $u \in F^2$ sees $|F| + \chi(-1)(|F| - 1)$ points at algebraic distance $0$ and $|F| - \chi(-1)$ points at each of the $|F| - 1$ nonzero distances in $F$. Whether $\chi(-1) = 1$ or $\chi(-1) = -1$, summing the squared circle sizes gives $\sum_{x \in F} |\{v \in F^2 : \|u - v\| = x\}|^2 = |F|^3 + |F|^2 - |F|$ per center and therefore
  $$N = |F|^2 (|F|^3 + |F|^2 - |F|) = |F|^5 + |F|^4 - |F|^3 = \Theta(|F|^5) = \Theta(|E|^{5/2})$$
  (for example, for $F = \mathbb{F}_3$, $N = 3^5 + 3^4 - 3^3 = 297$, whereas $|F|^{5/2} = 3^{5/2} = 9\sqrt{3} < 27$ and $|E|^{5/2} = 9^{5/2} = 243$; in characteristic $2$, where $\|u - v\| = (u_1 - v_1 + u_2 - v_2)^2$, every circle in $F^2$ has cardinality $|F|$, giving $N = |F|^5 = |E|^{5/2}$, still distinct from $|F|^{5/2}$; line 208 writes `$N = |F|^{5/2}$` instead of $N = \Theta(|E|^{5/2})$). Inserting $N = \Theta(|E|^{5/2})$ into Lemma 3.1 gives $|\Delta_u(E)| = \Omega(|E|^3 / |E|^{5/2}) = \Omega(|E|^{1/2}) = \Omega(|F|)$.
- **Lean evaluation and counterexample** (inside `namespace Papers.arxiv_1610_03172`):
  - Exact subfield-product identities $N = |K|^5 + |K|^4 - |K|^3$ (odd characteristic) and $N = |K|^5$ (characteristic $2$), plus specialization to $K = L = \mathbb{F}_3$ ($N = 297$ vs. $3^{5/2} < 27$ and $9^{5/2} = 243$): `equidistantTripleCount_subfield_product`, `equidistantTripleCount_subfield_product_of_charTwo`, and `equidistantTripleCount_subfield_zmod3_ne_rpow` (`Papers/arxiv_1610_03172/Basic.lean`).

## Source & Attribution

- **Title**: *Pinned algebraic distances determined by Cartesian products in $\mathbb{F}_p^2$*
- **Author(s)**: Giorgis Petridis
- **Copyright**: Copyright © 2016 Giorgis Petridis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.03172v2 (`arXiv:1610.03172v2`); Proceedings of the American Mathematical Society, volume 145, issue 11, pp. 4639-4645, 2017
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1610_03172/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable definition, lemma, claim, theorem, and proof step in **Sections 1–4** of `arXiv:1610.03172v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero conditional hypotheses. All declarations reside inside `namespace Papers.arxiv_1610_03172`:

1. **Planar algebraic distance sets** (Section 1): the planar quadratic norm $\|u - v\| = (u_1 - v_1)^2 + (u_2 - v_2)^2$ (`PlanarDistance.planarNormSq`), full algebraic distance set $\Delta(E)$, pinned algebraic distance set $\Delta_u(E)$, the Cartesian-product sumset identity $\Delta_{(a, b)}(A \times A) = (A - a)^2 + (A - b)^2$, and the isotropic-line and finite-subfield evaluations.
2. **Rudnev's point-plane incidence theorem** (Section 2, Theorem 2.1): genuine affine planes (`IsAffineHyperplane`) in $\mathbb{F}_p^3$, point-plane incidences (`affineSubspaceIncidences`), and the bound $I(P, S) = O(|P|^{3/2} + k |P|)$ under $|P| = |S| = O(p^2)$, derived under standard Lean axioms from `PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence`.
3. **Cauchy–Schwarz averaging argument** (Section 3, Lemma 3.1): the equidistant-triple count $N = |\{(u, v, w) \in E^3 : \|u - v\| = \|u - w\|\}|$, its second-moment fiber expansion, the lower bound $\exists u \in E,\, |\Delta_u(E)| \ge |E|^3 / N$, and the isotropic-line and finite-subfield product evaluations.
4. **Main theorem and proof** (Section 1, Theorem 1.1, and Section 4): the coordinate reduction, the $\le 4 |A|^4$ bound on degenerate triples ($v_1 = w_1$ or $v_2 = w_2$), the three-dimensional point/plane sets $P$ and $\Pi$ with exact off-diagonal cardinalities $|P| = |\Pi| = |A|^3 - |A|^2 \le |A|^3$ and incidence bijection, the collinearity bound $k \le 2 |A|$, the distance-energy bound $N = O(|A|^{9/2})$, the $|A| = O(p^{2/3})$ `Claim`, the subset-sampling deduction of $|\Delta_{(a, b)}(A \times A)| = \Omega(\min\{p, |A|^{3/2}\})$, and concrete $\mathbb{F}_3$/$\mathbb{F}_5$ witnesses.

## Source-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_1610_03172` unless explicitly qualified.

| Paper Item (`Cart_Dist.tex`, `arXiv:1610.03172v2`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, lines 97–109 & 138 ($\|u - v\|$, $\Delta(E)$, $\Delta_u(E)$, isotropic line, subfield product, $\Delta_{(a,b)}(A \times A) = (A - a)^2 + (A - b)^2$) | `Basic.lean` | `PlanarDistance.planarNormSq`, `algebraicDistSet`, `pinnedDistSet`, `pinnedDistSet_product_eq`, `algebraicDistSet_and_equidistantTripleCount_isotropicLine`, `algebraicDistSet_subfield_product` |
| Sec. 1 & 4, Theorem 1.1 (lines 131–138, 221–233) | `CartesianDistances.lean` | `exists_const_pinnedDistSet_cartesian_ge`, `exists_const_pinnedDistSet_product_ge` |
| Sec. 2, Theorem 2.1 (lines 154–157) | `RudnevIncidence.lean` | `IsAffineHyperplane`, `affineSubspaceIncidences`, `dotPlane`, `isHyperplane_dotPlane`, `exists_const_rudnev_point_plane_charP`, `exists_const_rudnev_point_plane_zmod` |
| Sec. 3, Lemma 3.1 & isotropic/subfield remarks (lines 174–208) | `Basic.lean` | `equidistantTripleCount`, `equidistantTripleCount_eq_sum_sq`, `exists_mem_card_pinnedDistSet_mul_ge`, `exists_mem_card_pinnedDistSet_ge`, `equidistantTripleCount_eq_cube_of_zero_dist`, `equidistantTripleCount_subfield_product`, `equidistantTripleCount_subfield_product_of_charTwo`, `equidistantTripleCount_subfield_zmod3_ne_rpow` |
| Sec. 4, `Claim` (lines 226–228, 271–274) | `CartesianDistances.lean` | `exists_const_pinnedDistSet_cartesian_ge_of_card_le` |
| Sec. 4, Coordinate equation & $v_i = w_i$ bound (lines 235–244) | `PointPlaneReduction.lean` | `planarNormSq_sub_eq_iff_coord`, `planarNormSq_sub_eq_iff_tripleDot`, `card_degenerate_equidistant_triples_le` |
| Sec. 4, First, Second & Third steps (lines 247–261) | `PointPlaneReduction.lean` | `cartesianPointSet`, `cartesianPlaneSet`, `card_cartesianPointSet`, `card_cartesianPlaneSet`, `card_cartesianPointSet_le_cube`, `card_nondegenerate_equidistant_triples_eq_incidences`, `equidistantTripleCount_cartesian_le_add_incidences` |
| Sec. 4, Fourth & Fifth steps (lines 263–269) | `CartesianDistances.lean` | `affineMaxCollinear_cartesianPointSet_le`, `exists_const_equidistantTripleCount_cartesian_le` |
| Concrete $\mathbb{F}_3$ discrepancy counterexamples & $\mathbb{F}_5$ witness | `CartesianDistances.lean` | `coord_sign_zmod3_counterexample`, `card_cartesianPointSet_zmod3_counterexample`, `nondegenerate_witness_zmod5` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_1610_03172/Basic.lean` | Planar algebraic and pinned distance sets, Lemma 3.1, and isotropic-line / finite-subfield evaluations |
| `Papers/arxiv_1610_03172/RudnevIncidence.lean` | Affine planes in $F^3$, projective incidence bridge, and Theorem 2.1 |
| `Papers/arxiv_1610_03172/PointPlaneReduction.lean` | Coordinate reduction, degenerate-triple bound, 3D point/plane construction, exact cardinalities, and incidence bijection |
| `Papers/arxiv_1610_03172/CartesianDistances.lean` | Collinearity bound $k \le 2 |A|$, $N = O(|A|^{9/2})$, `Claim`, Theorem 1.1, and $\mathbb{F}_3$/$\mathbb{F}_5$ witnesses |

## Building & Checking

```bash
lake build Papers.arxiv_1610_03172.CartesianDistances
lake exe runLinter --no-build Papers.arxiv_1610_03172.CartesianDistances
lake exe axioms --module Papers.arxiv_1610_03172.CartesianDistances
```
