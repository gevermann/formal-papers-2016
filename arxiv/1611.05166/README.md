# Convergence of Partial Maps via Bornology Through Ideal (`arXiv:1611.05166`)

Lean 4 (`v4.36.0`, `module` system) formalization of Prasanta Malik and Argha Ghosh,
*Convergence of partial maps via bornology through ideal and its characterization*
(`arXiv:1611.05166`, dated 2016-11-16).

## Formalization Notes

Notes on Prasanta Malik and Argha Ghosh, *Convergence of partial maps via bornology through ideal and its characterization* (`arXiv:1611.05166`, dated 2016-11-16, `main.tex`).

### 1. Cofinal vs. $I$-Positive Subsets in Definition 3.4 and Proposition 3.5

- **Source location**: Section 3, Definition 3.4 (`main.tex`, lines 372–374) and Proposition 3.5 (lines 376–394).
- **Note**: Definition 3.4 quantifies over cofinal subsets $\Gamma_0 \subseteq \Gamma$ and requires $x \in D$ and $u(x) = I_{\Gamma_0}\text{-}\lim u_\gamma(x)$ whenever $x \in D_\gamma$ for all $\gamma \in \Gamma_0$. For the elementary cofinality ideal $I_0$ (`Order.Ideal.cofinal Γ`) on a nonempty directed set, $\Gamma_0$ is cofinal if and only if $\Gamma_0 \notin I_0$ (`Order.Ideal.isCofinal_iff_notMem_cofinal`). However, for a general nontrivial $D$-admissible ideal $I$ strictly containing $I_0$, a cofinal subset $\Gamma_0 \subseteq \Gamma$ can belong to $I$ (making the trace ideal $I_{\Gamma_0}$ improper, so $A \cap \Gamma_0$ fails to be nonempty for $A \in \mathbb{F}(I)$). Taking $X = Y = \mathbb{R}$ with the metric bornology, $\Gamma = \mathbb{N}$, $I = \{A \subseteq \mathbb{N} \mid (A \setminus 2\mathbb{N}) \text{ is finite}\}$ (`Order.Ideal.evenExtensionIdeal`, which is nontrivial and $D$-admissible), $u = (\{0\}, 0)$, and $u_n = (\{0, 1\}, 0)$ for even $n$ and $(\{0\}, 0)$ for odd $n$, every map is continuous and $(u_n)$ converges in $\mathcal{P}_I(\mathcal{B})$ to $u$, yet $1 \in D_n$ holds on the cofinal set $\Gamma_0 = 2\mathbb{N}$ while $1 \notin D = \{0\}$.
- **Lean counterexamples**: `Papers.arxiv_1611_05166.PartialMap.erratum_1_prop_3_5_counterexample` and `Papers.arxiv_1611_05166.PartialMap.erratum_1_literal_prop_3_5_false` in `Papers/arxiv_1611_05166/Characterizations.lean`.
- **Amended formalization**: Replacing the hypothesis on $\Gamma_0$ with $\Gamma_0 \notin I$ (equivalently `(I.trace Γ₀).IsProper`) makes Proposition 3.5 true in full generality (`Papers.arxiv_1611_05166.PartialMap.prop_3_5_repaired`, `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal_pos`), and specializes directly to cofinal subsets when $I = I_0$ (`Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal`).

### 2. Upper Bornological Domain Convergence in Theorem 3.6

- **Source location**: Section 3, Theorem 3.6 (`main.tex`, lines 396–428; line 405 also writes "proposition 3.5", a misnumbered internal reference intended as Proposition 3.2 / Beer et al. [1, Prop. 3.5] rather than Proposition 3.5 at line 376).
- **Note**: When $(D, u)$ is strongly uniformly continuous relative to $\mathcal{B}$, the forward implication from $\mathcal{P}_I^+(\mathcal{B})$-convergence to the $\sup\text{--}\sup$ condition holds unconditionally (`Papers.arxiv_1611_05166.PartialMap.thm_3_6_necessity`). The converse equivalence stated in Theorem 3.6 omits upper bornological domain convergence $D \in \mathcal{B}_I^+\text{-}\lim D_\gamma$. Taking $X = Y = \mathbb{R}$ with the metric bornology, $\Gamma = \mathbb{N}$, $I = I_0$, $u = (\{0\}, 0)$, and $u_n = (\{10\}, 0)$, $(D, u)$ is strongly uniformly continuous and choosing $\zeta = 20$ gives nonempty $B_d(z, 20) \cap D = \{0\}$ for every $z \in D_n = \{10\}$ with supremum $|0 - 0| = 0 < \varepsilon$, so the $\sup\text{--}\sup$ condition holds independently of any empty-set supremum convention, yet $\mathcal{P}_I^+(\mathcal{B})$-convergence fails because $\{10\} \not\subseteq (-1, 1) = D^1$. (At $\zeta < 10$, $B_d(10, \zeta) \cap D$ is moreover empty whereas the infimum in Proposition 3.2 is $+\infty$.)
- **Lean counterexamples**: `Papers.arxiv_1611_05166.PartialMap.erratum_2_thm_3_6_counterexample` and `Papers.arxiv_1611_05166.PartialMap.erratum_2_literal_thm_3_6_false` in `Papers/arxiv_1611_05166/Characterizations.lean`.
- **Amended formalization**: Pairing the $\sup\text{--}\sup$ condition with upper bornological convergence of domains `Bornology.IsUpperFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain` yields the exact equivalence (`Papers.arxiv_1611_05166.PartialMap.thm_3_6_repaired`).

### 3. Upper Bornological Domain Convergence in Theorem 3.7

- **Source location**: Section 3, Theorem 3.7 (`main.tex`, lines 430–463; line 444 refers to Theorem 3.6 as "theorem 3.2").
- **Note**: Under enlargement stability of $\mathcal{B}$ and relative uniform continuity of $(D, u)$, Theorem 3.7 characterizes two-sided $\mathcal{P}_I(\mathcal{B})$-convergence via the $\sup\text{--}\sup$ condition (1) and lower domain convergence $D \in \mathcal{B}_I^-\text{-}\lim D_\gamma$ (2), omitting upper domain convergence $D \in \mathcal{B}_I^+\text{-}\lim D_\gamma$ because the proof relies on Theorem 3.6 for the $\mathcal{P}_I^+(\mathcal{B})$ half. Taking $X = Y = \mathbb{R}$ with the enlargement-stable metric bornology, $\Gamma = \mathbb{N}$, $I = I_0$, $u = (\{0\}, 0)$, and $u_n = (\{0, 10\}, 0)$ satisfies relative uniform continuity of $u$, (1) with witness $\zeta = 20$ (giving nonempty $B_d(z, 20) \cap D = \{0\}$ for every $z \in D_n$ and supremum $0 < \varepsilon$), and (2) (since $\{0\} \subseteq \{0, 10\}$), while $\{0, 10\}$ fails to upper bornologically converge to $\{0\}$, so $\mathcal{P}_I(\mathcal{B})$-convergence fails. (A minor proof-step detail at lines 449–456 chooses $\zeta$ depending simultaneously on $B^\zeta \in \mathcal{B}$ and on (1) applied to $B^\zeta$; choosing $\zeta_0 > 0$ with $B^{\zeta_0} \in \mathcal{B}$ first, applying (1) to $B^{\zeta_0}$ to get $\zeta_1 > 0$, and setting $\zeta = \min(\zeta_0, \zeta_1)$ resolves this cleanly.)
- **Lean counterexamples**: `Papers.arxiv_1611_05166.PartialMap.erratum_3_thm_3_7_counterexample` and `Papers.arxiv_1611_05166.PartialMap.erratum_3_literal_thm_3_7_false` in `Papers/arxiv_1611_05166/Characterizations.lean`.
- **Amended formalization**: Requiring full two-sided bornological domain convergence `Bornology.IsFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain` alongside `IsSupSupIdealLim` gives the exact equivalence (`Papers.arxiv_1611_05166.PartialMap.thm_3_7_repaired`).

### 4. Minor Notation Notes (Not Statement Discrepancies)

- **Domain intersection in Proposition 3.2 (`main.tex`, line 271)**: The display in Proposition 3.2 writes $\inf_{x \in B_d(z, \varepsilon)} \mu(u(x), u_\gamma(z))$ without writing $\cap D$, whereas its proof (lines 281–297), Proposition 3.3 (line 314), and Theorems 3.4, 3.6, and 3.7 all restrict $x$ to $B_d(z, \varepsilon) \cap D$ since $u$ is defined on $D$.
- **Nontriviality of $I_0$ (`main.tex`, line 141)**: The elementary ideal $I_0$ (`Order.Ideal.cofinal Γ`) is always proper on any nonempty directed set $\Gamma$ (`Order.Ideal.isProper_cofinal`), and satisfies $I_0 \neq \{\emptyset\}$ when $\Gamma$ has no top element (`Order.Ideal.isNontrivial_cofinal` under `[NoMaxOrder Γ]`).

## Source & Attribution

- **Title**: Convergence of partial maps via bornology through ideal and its characterization
- **Authors**: Prasanta Malik, Argha Ghosh (Department of Mathematics, University of Burdwan)
- **Source**: `arXiv:1611.05166` ([https://arxiv.org/abs/1611.05166](https://arxiv.org/abs/1611.05166)), `arXiv math.FA (2016)`, publication date `2016-11-16` (`main.tex`)
- **Copyright / Public-Domain Status**: Dedicated to the public domain by the creators / rights holders under CC0 1.0 Universal
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication) — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0 Universal).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1611_05166/*.lean` and `README.md`) is an AI-generated formalization adapted from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Prasanta Malik, Argha Ghosh, or any institution is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or conjectures.
- **Coverage**: Formalizes all definitions, propositions, and theorems in Sections 1–3 of `main.tex` on arbitrary metric spaces `(X, d)` and `(Y, μ)`, arbitrary bornologies `b : Bornology X`, and arbitrary order ideals `I : Order.Ideal (Set Γ)`.
- **Extended-real sup/inf formulation**: In Propositions 3.2–3.3 and Theorems 3.6–3.7, the `sup`–`inf` and `sup`–`sup` conditions are expressed in `ENNReal` (`ℝ≥0∞`) via `edist`, ensuring canonical behavior (`sSup ∅ = 0`, `sInf ∅ = ∞`, and `sSup` unbounded `= ∞`) on empty or unbounded domain slices.
- **Statement discrepancies (`## Formalization Notes`)**: Three statements in Section 3 omit side hypotheses needed for their sufficiency or pointwise implications—`Γ₀ ∉ I` in Definition 3.4 / Proposition 3.5, and upper bornological domain convergence `D ∈ ℬ_I^+-lim D_γ` in Theorems 3.6 and 3.7. Each literal gap is shown not to hold as stated via counterexample on `ℝ` satisfying every standing paper assumption, and the sharp amended theorems are proved in full; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Preliminaries: ideals, filters, $D$-admissibility | Section 2, Defs. 2.1–2.5 | `PaperLib.Order.IdealConvergence` | `Order.Ideal.toFilter`, `Filter.toIdeal`, `Order.Ideal.IsNontrivial`, `Order.Ideal.cofinal`, `Order.Ideal.IsDAdmissible`, `Order.Ideal.trace`, `Order.Ideal.evenExtensionIdeal` |
| Preliminaries: bornological convergence, enlargement stability, strong UC | Section 2, Defs. 2.6–2.7 & Sec. 3 | `PaperLib.Topology.BornologyConvergence` | `Bornology.totallyBounded`, `Bornology.IsEnlargementStable`, `Bornology.IsLowerFilterLim`, `Bornology.IsUpperFilterLim`, `Bornology.IsFilterLim`, `Bornology.IsUniformContinuousRel`, `Bornology.IsStrongUniformContinuousRel` |
| Partial maps & bornological $I$-convergence | Secs. 1–2 (Defs. 2.8–2.9), Sec. 3 (Defs. 3.1–3.3) | `Papers.arxiv_1611_05166.PartialMaps` | `Papers.arxiv_1611_05166.PartialMap`, `PartialMap.graph`, `PartialMap.imageOn`, `PartialMap.IsContinuous`, `PartialMap.IsLowerIdealLim`, `PartialMap.IsUpperIdealLim`, `PartialMap.IsIdealLim`, `PartialMap.IsLowerLim`, `PartialMap.IsUpperLim`, `PartialMap.IsLim` |
| Domain projection, inf-sup criteria, graphical equivalence | Sec. 3 (Props. 3.1–3.3, Thm. 3.4) | `Papers.arxiv_1611_05166.Basic` | `PartialMap.prop_3_1_lower`, `PartialMap.prop_3_1_upper`, `PartialMap.prop_3_1`, `PartialMap.prop_3_2_upper_iff_iSup_iInf`, `PartialMap.prop_3_3_lower_iff_iSup_iInf`, `PartialMap.thm_3_4_graph_lower`, `PartialMap.thm_3_4_graph_upper`, `PartialMap.thm_3_4_graph` |
| Pointwise $I$-convergence & UC characterizations | Sec. 3 (Def. 3.4, Prop. 3.5, Thms. 3.6–3.7) | `Papers.arxiv_1611_05166.Characterizations` | `PartialMap.IsPointwiseIdealLim`, `PartialMap.IsPointwisePosIdealLim`, `PartialMap.prop_3_5_repaired`, `PartialMap.prop_3_5_cofinal`, `PartialMap.IsSupSupIdealLim`, `PartialMap.thm_3_6_necessity`, `PartialMap.thm_3_6_repaired`, `PartialMap.thm_3_7_necessity`, `PartialMap.thm_3_7_repaired`, `PartialMap.erratum_1_*`, `PartialMap.erratum_2_*`, `PartialMap.erratum_3_*`, `PartialMap.joint_satisfiability_unitIntervalShiftSeq_evenExtension` |
