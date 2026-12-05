# On the Existence of Solutions for a Generalized Strong Vector Quasi-Equilibrium Problem

Lean 4 formalization of Monica Patriche, *"On the existence of solutions for a generalized strong vector quasi-equilibrium problem"* (`arXiv:1605.03127v1`).

## Formalization Notes

The notes below record statement discrepancies identified in Monica Patriche, *"On the existence of solutions for a generalized strong vector quasi-equilibrium problem"* (`arXiv:1605.03127v1`, `main.tex`), together with the corresponding Lean 4 counterexamples in `Papers/arxiv_1605_03127/Counterexamples.lean` and amended theorems in `Papers/arxiv_1605_03127/AuxiliaryCorrespondences.lean` and `Papers/arxiv_1605_03127/ExistenceTheorems.lean`.

### 1. Ambient Target Space for $F$ and Ordering Cone $C$ (`main.tex` lines 63–64, 390, 511, 528)

- **Compiled source (`arXiv:1605.03127v1`)**: Section 1 (`main.tex` lines 61–64) introduces $X$ as a nonempty, convex, compact subset of a Hausdorff locally convex space $E$, writes $F : X \times X \times X \to 2^X$, and states that $C \subset X$ is a nonempty closed convex cone with $\mathrm{int}\,C \neq \emptyset$ (repeated in Theorems 6 and 7 at `main.tex` lines 390, 511, and 528). By contrast, Section 2 (`main.tex` lines 103–123, following Luc [13] and Long–Huang–Teo [12]) defines cone continuity and proper $C$-quasi-convexity for correspondences taking values in a topological vector space $Y$ ordered by a cone $C \subseteq Y$, and the proof of Theorem 6 (`main.tex` lines 483, 491–493) uses neighborhoods of the origin and local convexity in the target space.
- **Note**: In any Hausdorff real topological vector space $E$, every compact subset $X \subseteq E$ is bounded, so any subset $C \subseteq X$ closed under positive scalar multiplication satisfies $C \subseteq \{0\}$. Consequently, if $E$ is nontrivial, $\mathrm{int}\,C = \emptyset$ (and on $X = [0, 1] \subseteq \mathbb{R}$, the subspace interior of $C$ in $X$ is also empty).
- **Lean counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_1605_03127.eq_zero_of_mem_cone_subset_isCompact`
  - `Papers.arxiv_1605_03127.interior_eq_empty_of_cone_subset_isCompact`
  - `Papers.arxiv_1605_03127.subspace_interior_eq_empty_of_cone_subset_unitInterval`
- **Formalized statement**: `Papers.arxiv_1605_03127.IsGSVQEPSolution` (`AuxiliaryCorrespondences.lean`) and all Section 3 existence theorems (`ExistenceTheorems.lean`) allow $F : X \times X \times X \to \mathcal{P}(Y)$ and $C \subseteq Y$ in an ambient topological additive group or real topological vector space $Y$ (including $Y = E$ as a special case).

### 2. Open-Neighborhood Approximation in Theorem 4 Condition d) and Theorem 5 (`main.tex` lines 279, 325, 354, 364–366)

- **Compiled source (`arXiv:1605.03127v1`)**: In Theorem 4 condition d) (`main.tex` line 279), the conclusion of the open-neighborhood approximation hypothesis is printed as *"for every open set $G$ with $G \supset \mathcal{C}$, there exists $k \in \mathbb{N}^*$ such that $G_k \subseteq \mathcal{C}$"*, whereas line 296 of the proof of Theorem 4 and Theorem 5 condition c4) (`main.tex` line 341) use $G_k \subseteq G$. In the proof of Theorem 5 (`main.tex` lines 364–366), it is stated that Assumption c4) implies $G_k \subseteq \mathcal{C}$ for some $k \in \mathbb{N}^*$. In addition, Theorem 5 condition c) (`main.tex` line 325) introduces $U_k = \{(x, y) \in X \times X : A(x) \cap P_k(x, y) = \emptyset\}$ whereas c1)–c2) and line 354 write $G_k^+(x) = U_k^+(x) \cap A(x)$ with $U_k^+(x) = \{y \in X : \overline{A}(x) \cap P_k(x, y) = \emptyset\}$.
- **Note**: On $X = [0, 1] \subseteq \mathbb{R}$ with $A(x) = X$, $P(x, y) = \{u \in X \mid y \neq 0\}$, and $P_k(x, y) = \{u \in X \mid k^{-1} < y\}$, all assumptions a)–c4) of Theorem 5 hold, yet $G_k = [0, 1] \times [0, k^{-1}]$ is not contained in $\mathcal{C} = [0, 1] \times \{0\}$ for any $k \in \mathbb{N}^+$. Similarly, on $X = [0, 1]$ with $A(x) = [0, 1)$ and $P_k(x, y) = \{1\}$, the literal upper section $\{y \in X \mid A(x) \cap P_k(x, y) = \emptyset\} \cap A(x) = [0, 1)$ differs from $\{y \in X \mid \overline{A}(x) \cap P_k(x, y) = \emptyset\} \cap A(x) = \emptyset$.
- **Lean counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_1605_03127.counterexample_theorem5_approx_not_subset_target`
  - `Papers.arxiv_1605_03127.counterexample_theorem5_literal_upper_section_ne`
- **Amended formulations (`AuxiliaryCorrespondences.lean`)**:
  - `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx` uses $G_k \subseteq O$ for open neighborhoods $O \supseteq \mathcal{C}$ (weakening the printed hypothesis of Theorem 4).
  - Both `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx` ($\overline{A}(x)$ in $U_k$) and `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx` (literal $A(x)$ in $U_k$, deduced via $A(x) \subseteq \overline{A}(x)$) hold unconditionally.

### 3. Cone Avoidance vs Interior Avoidance in Theorem 6 Condition b) (`main.tex` lines 397–400, 417–421)

- **Compiled source (`arXiv:1605.03127v1`)**: Theorem 6 condition b) (`main.tex` lines 397–400) assumes that for each $x \in X$ there exists $y \in A(x)$ such that $F(u, y, z) \not\subseteq \mathrm{int}\,C$ for all $u, z \in \overline{A}(x)$, and concludes (`main.tex` lines 408–411) that there exists $x^* \in A(x^*)$ with $F(u, x^*, z) \not\subseteq \mathrm{int}\,C$ for all $u, z \in A(x^*)$. In the proof (`main.tex` lines 417–421), $P(x, y)$ is defined using $F(u, y, z) \subseteq C$ (since closedness of $C$ is needed in lines 479–495 to establish openness of $D(y)$), and line 420 states that Assumption b) implies $\{y \in X \mid \overline{A}(x) \cap P(x, y) = \emptyset\} \cap A(x) \neq \emptyset$.
- **Note**: Because $\partial C = C \setminus \mathrm{int}\,C$ can be nonempty, $F(u, y, z) \not\subseteq \mathrm{int}\,C$ does not imply $F(u, y, z) \not\subseteq C$. On $E = Y = \mathbb{R}$, $X = [0, 1]$, pointed closed convex cone $C = [0, \infty)$ ($\mathrm{int}\,C = (0, \infty)$), constraint correspondence $A(x) = (x/2, 1]$ for $x < 1$ and $A(1) = (1/2, 1)$, and smooth bilinear payoff $F(u, y, z) = \{(1 - y)(1 - 2u)\}$, all hypotheses a)–d) of Theorem 6 hold (witnessed by $y = 1$ for $x < 1$ and $y = 3/4$ for $x = 1$), yet no $x^* \in X$ satisfies $x^* \in A(x^*)$ and $\forall u, z \in A(x^*),\; F(u, x^*, z) \not\subseteq \mathrm{int}\,C$.
- **Lean counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_1605_03127.counterexample_literal_theorem6`
- **Amended formulations (`ExistenceTheorems.lean`)**:
  - `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex` (and `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_not_subset_cone`) replaces $\mathrm{int}\,C$ by $C$ in hypothesis b), matching line 420 of the proof and yielding $x^* \in A(x^*)$ solving GSVQEP.
  - `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous` retains $\mathrm{int}\,C$ in hypothesis b) when $C$ is a closed convex cone with $\mathrm{int}\,C \neq \emptyset$, $\overline{A}$ is lower hemicontinuous, and $F$ is upper hemicontinuous with compact values, proving existence of a GSVQEP solution $x^* \in \overline{A}(x^*)$ via the interior-shift approximation $F_k(q) = F(q) - \{k^{-1} e\}$.

### 4. Adherence Domain and Cone Avoidance in Theorem 7 Condition d) (`main.tex` lines 529–536, 598–603)

- **Compiled source (`arXiv:1605.03127v1`)**: Theorem 7 (`main.tex` lines 529–536) defines $U_k = \{(x, y) \in X \times X \mid \forall u, z \in \overline{A}(x),\; F_k(u, y, z) \not\subseteq \mathrm{int}\,C\}$ and states condition d1) with $z \in A(x)$ and $F_k(u, y, z) \not\subseteq \mathrm{int}\,C$, whereas the proof (`main.tex` lines 598–603) defines $P_k(x, y) = \{u \in X \mid \exists z \in \overline{A}(x),\; F_k(u, y, z) \subseteq C\}$ (matching condition d4)) and equates $U_k$ with $\{(x, y) \in X \times X \mid \overline{A}(x) \cap P_k(x, y) = \emptyset\}$.
- **Note**: On $E = Y = \mathbb{R}$, $X = [0, 1]$, $C = [0, \infty)$, $A(x) = ((1 - x)/2, (1 - x)/2 + 1/2)$ (so $\overline{A}(x) = [(1 - x)/2, (1 - x)/2 + 1/2]$ is lower hemicontinuous), $F(u, y, z) = \{3/4 - y\}$, and $F_k(u, y, z) = \{1\}$ if $|u - z| \ge 1/2$ and $\{0\}$ otherwise, every hypothesis a), b), c), and d1)–d5) of Theorem 7 holds as printed (since $|u - z| < 1/2$ for $u \in \overline{A}(x)$ and $z \in A(x)$, while $|u - z| = 1/2$ at the endpoints of $\overline{A}(x)$ makes $U_k = \emptyset$), yet every $x^* \in \overline{A}(x^*)$ lies in $[1/3, 2/3]$ where $3/4 - x^* \ge 1/12 > 0$, so GSVQEP has no solution in $X$.
- **Lean counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_1605_03127.counterexample_literal_theorem7`
- **Amended formulation (`ExistenceTheorems.lean`)**:
  - `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx` formulates $U_k$ and condition d1) using $z \in \overline{A}(x)$ and $F_k(u, y, z) \not\subseteq C$, matching $P_k$ in lines 598–603 and condition d4).

## Source & Attribution

- **Title**: On the existence of solutions for a generalized strong vector quasi-equilibrium problem
- **Author**: Monica Patriche (University of Bucharest)
- **Copyright**: Copyright © 2016 Monica Patriche (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1605.03127 (`arXiv:1605.03127v1`, submitted 2016-05-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind as described in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1605_03127/` and `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:1605.03127v1`, translating its definitions, auxiliary correspondence theorems, and generalized strong vector quasi-equilibrium existence results into Lean 4 (together with formal counterexamples and repaired statements for four statement discrepancies documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Every formalizable definition, lemma, corollary, and theorem of `arXiv:1605.03127v1` (Sections 1–3; Section 4 consists solely of brief concluding prose remarks) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms:

- **Continuous selection and Tychonoff fixed-point infrastructure**: Both the Yannelis–Prabhakar continuous selection lemma for correspondences with nonempty convex values and open lower sections on paracompact Hausdorff spaces and Tychonoff's fixed-point theorem on nonempty compact convex subsets of Hausdorff locally convex real topological vector spaces are proved unconditionally under standard Lean axioms.
- **Generalized strong vector quasi-equilibrium problem (GSVQEP)**: Formulated on nonempty compact convex subsets $X$ of Hausdorff locally convex real topological vector spaces $E$ with correspondences $F : X \times X \times X \to \mathcal{P}(Y)$ into topological additive groups or real topological vector spaces $Y$ ordered by closed cones $C \subseteq Y$ (including $Y = E$ as a special case).
- **Statement discrepancies and two-dimensional benchmark**: Four statement discrepancies in `arXiv:1605.03127v1` (concerning the cone inclusion $C \subset X$, the neighborhood approximation condition in Theorem 4/5, and $\mathrm{int}\,C$ vs $C$ / $A(x)$ vs $\overline{A}(x)$ in Theorems 6 and 7) are documented in `## Formalization Notes` with counterexamples and sharp amended theorems, accompanied by a concrete two-dimensional Pareto-cone benchmark on $[0, 1]^2 \subseteq \mathbb{R}^2$ with state-dependent constraints and multi-valued box payoffs.

## Section-to-Module Mapping

| Paper Section (`arXiv:1605.03127v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex` lines 53–71): Problem GSVQEP | `Papers/arxiv_1605_03127/AuxiliaryCorrespondences.lean` | `Papers.arxiv_1605_03127.IsGSVQEPSolution` |
| Section 2 (`main.tex` lines 73–374): Lemma 1, graph adherence, cone continuity, proper $C$-quasi-convexity, Theorems 1–5, Corollary 1 | `Papers/arxiv_1605_03127/AuxiliaryCorrespondences.lean` | `Papers.arxiv_1605_03127.graphAdherence`, `Papers.arxiv_1605_03127.IsUpperConeContinuous`, `Papers.arxiv_1605_03127.IsLowerConeContinuous`, `Papers.arxiv_1605_03127.isLowerConeContinuous_neg_singleton`, `Papers.arxiv_1605_03127.IsProperlyConeQuasiconvex`, `Papers.arxiv_1605_03127.exists_continuous_selection_of_hasOpenLowerSections`, `Papers.arxiv_1605_03127.exists_mem_diag_of_openLower_convexUpper`, `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_openLowerSections`, `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_disjoint`, `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_graphAdherence`, `Papers.arxiv_1605_03127.exists_diag_empty_of_convex_open`, `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx`, `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx`, `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx` |
| Section 3 (`main.tex` lines 376–626): Theorems 6–7, interior-shift approximation, and 2D Pareto benchmark | `Papers/arxiv_1605_03127/ExistenceTheorems.lean` | `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_not_subset_cone`, `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex`, `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx`, `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous`, `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_paretoSquare`, `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_paretoSquare` |
| Statement-discrepancy counterexamples | `Papers/arxiv_1605_03127/Counterexamples.lean` | `Papers.arxiv_1605_03127.eq_zero_of_mem_cone_subset_isCompact`, `Papers.arxiv_1605_03127.interior_eq_empty_of_cone_subset_isCompact`, `Papers.arxiv_1605_03127.subspace_interior_eq_empty_of_cone_subset_unitInterval`, `Papers.arxiv_1605_03127.counterexample_theorem5_approx_not_subset_target`, `Papers.arxiv_1605_03127.counterexample_theorem5_literal_upper_section_ne`, `Papers.arxiv_1605_03127.counterexample_literal_theorem6`, `Papers.arxiv_1605_03127.counterexample_literal_theorem7` |
