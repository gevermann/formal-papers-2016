# Formalization of `arXiv:1606.05039v1`

## Formalization Notes

Every theorem, lemma, and corollary stated in Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen, *"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"* (`arXiv:1606.05039v1`, `https://arxiv.org/abs/1606.05039`), holds as stated. Three minor proof-step and editorial discrepancies occur inside the proofs of Theorem 2.1 and Lemma 6.2 in the source LaTeX (`main.tex`); each has a direct repair and has been verified in Lean 4.

---

### 1. Proof of Theorem 2.1, Case 2, Subcase 2.2 (Eq. (2.7))

- **Source Location**: Section 2, Proof of Theorem 2.1, Case 2 ($k$ even), Subcase 2.2 ($n = 2l$ even with $n > A(k)$), `main.tex`, lines 189–196.
- **Note**: To express $f^2(n)$ via the Brahmagupta–Fibonacci relation Eq. (2.3), the text sets $a = l - \frac{k}{2}$ and $b = c = d = 1$, claiming $ab + kcd = n = 2l$ and $ad - bc = l - \frac{k}{2} - 2$. However, substituting $b = c = d = 1$ yields
  $$ab + kcd = \left(l - \frac{k}{2}\right) \cdot 1 + k \cdot 1 \cdot 1 = l + \frac{k}{2} \ne 2l$$
  (for instance, at $k = 2$, $n = 8$, $l = 4$, one obtains $3 \cdot 1 + 2 \cdot 1 \cdot 1 = 5 \ne 8$), and $ad - bc = l - \frac{k}{2} - 1$.
- **Formalization**: Taking $b = 2$ instead of $b = 1$ (keeping $a = l - \frac{k}{2}$ and $c = d = 1$, matching Subcase 1.1 on line 119) gives $ab + kcd = 2l = n$, $ab - kcd = 2l - 2k > 0$, $ad + bc = l - \frac{k}{2} + 2$, and $ad - bc = l - \frac{k}{2} - 2 > 0$, yielding Eq. (2.7) and preserving Theorem 2.1.
- **Lean Verification** (`Papers/arxiv_1606_05039/Threshold.lean`):
  - `Papers.arxiv_1606_05039.subcase22_unit_b_counterexample`: verifies at $k = 2$, $l = 4$, $a = l - k/2$, $b = c = d = 1$ that $ab + kcd \ne 2l$.
  - `Papers.arxiv_1606_05039.subcase22_eq207_repaired`: proves the recurrence identity Eq. (2.7) for all even $k = 2m$ ($m \ge 1$) and even $n = 2l > A(k)$ using $a = l - m$, $b = 2$, $c = d = 1$.

---

### 2. Proof of Lemma 6.2 (Eqs. (6.8)–(6.9))

- **Source Location**: Section 6 ($k = 5$), Proof of Lemma 6.2, `main.tex`, lines 607–615.
- **Note**: Using $581 = 24^2 + 5 \cdot 1^2 = 9^2 + 5 \cdot 10^2$ and Lemma 6.1 ($f^2(9) = \frac{1}{3}(80b^2 - 77a^2)$, $f^2(10) = 33b^2 - 32a^2$), Eqs. (6.8)–(6.9) (lines 608 and 611) write
  $$f^2(24) = f^2(9) + 5f^2(10) - 5f^2(1) = \frac{1}{3}(575a^4 - 572a^2), \qquad \frac{1}{3}(575a^4 - 572a^2) - 36b^4 = 0,$$
  writing $a^4$ in place of $b^2$ in the leading term. On the genuine linear solution $f(n) = n$ of $f(u^2 + 5v^2) = f^2(u) + 5f^2(v)$ (where $a = f(1) = 1$, $b = f(2) = 2$, and $f^2(24) = 576$), the printed right-hand side evaluates to $\frac{1}{3}(575 \cdot 1^4 - 572 \cdot 1^2) = 1 \ne 576$.
- **Formalization**: The exact substitution is
  $$f^2(24) = \frac{1}{3}(80b^2 - 77a^2) + 5(33b^2 - 32a^2) - 5a^2 = \frac{1}{3}(575b^2 - 572a^2),$$
  giving $\frac{1}{3}(575b^2 - 572a^2) - 36b^4 = 0$. At the spurious root $a^2 = -\frac{175}{36}$ and $b^2 = \frac{2465}{36}$, the amended identity yields $\frac{505825}{36} \ne \frac{6076225}{36} = 36b^4$, so $f(1) = \pm \frac{5\sqrt{7}}{6}i$ is still excluded and Lemma 6.2, Corollary 6.3, and Theorem 6.4 remain completely valid.
- **Lean Verification** (`Papers/arxiv_1606_05039/CaseFive.lean`):
  - `Papers.arxiv_1606_05039.eq608_counterexample`: exhibits the genuine solution $f(n) = n$ at $k = 5$ and proves $f(24)^2 \ne \frac{1}{3}(575 f(1)^4 - 572 f(1)^2)$.
  - `Papers.arxiv_1606_05039.eq608_repaired`: proves $f(24)^2 = \frac{1}{3}(575 f(2)^2 - 572 f(1)^2)$ for all solutions at $k = 5$, and `lemma603` completes the proof of Lemma 6.2 using this repaired relation.

---

### 3. Proof of Theorem 2.1, Subcases 1.1.2/1.1.3 and 1.2.2/1.2.3

- **Source Location**: Section 2, Proof of Theorem 2.1, Case 1 ($k$ odd), `main.tex`, lines 128–143 and 157–173.
- **Note**: In the statement of Theorem 2.1 (lines 84–95), item (2) is the linear family $f(n) \in \{n, \pm n\}$ and item (3) is the reciprocal family $f(n) \in \{\frac{1}{k+1}, \pm \frac{1}{k+1}\}$. Inside the proofs of Subcase 1.1 ($n$ odd) and Subcase 1.2 ($n$ even), the subcase headings `(2)` and `(3)` are transposed: Subcases 1.1.2 (line 128) and 1.2.2 (line 157) treat the reciprocal family $\frac{1}{k+1}$, whereas Subcases 1.1.3 (line 136) and 1.2.3 (line 166) treat the linear family $n$.
- **Formalization**: Reindexing the subcase headings to match items (2) and (3) of the theorem statement aligns the proof with Theorem 2.1 (`Papers.arxiv_1606_05039.theorem201` in `Papers/arxiv_1606_05039/Threshold.lean`).

## Source & Attribution

- **Title**: *A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$*
- **Author(s)**: Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen
- **Copyright**: Copyright © 2016 Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1606.05039 (`arXiv:1606.05039v1`; arXiv math.NT, submitted 15 June 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete Lean 4 formalization of all formalizable results in the preprint *"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"* (`arXiv:1606.05039v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no unproved axioms or external placeholders.

For a fixed positive integer $k \in \mathbb{N}_+$, consider arithmetic functions $f : \mathbb{N}_+ \to \mathbb{C}$ satisfying
$$f(u^2 + k v^2) = f(u)^2 + k f(v)^2 \qquad \text{for all } u, v \in \mathbb{N}_+.$$

1. **Threshold-Extension Theorem (Section 2, Theorem 2.1)**: For $k \ge 2$, let
   $$A(k) = \begin{cases} 6, & k = 2, \\ 7, & k = 3, \\ 2k, & k \ge 4. \end{cases}$$
   If $f$ agrees on $1 \le n \le A(k)$ with one of:
   - **(1) Zero family**: $f(n) = 0$;
   - **(2) Linear family**: $f(n) = n$ whenever $n = u^2 + k v^2$ for some $u, v \in \mathbb{N}_+$, and $f(n) = \pm n$ otherwise;
   - **(3) Reciprocal family**: $f(n) = \frac{1}{k+1}$ whenever $n = u^2 + k v^2$ for some $u, v \in \mathbb{N}_+$, and $f(n) = \pm \frac{1}{k+1}$ otherwise;

   then the corresponding characterization holds for all $n \in \mathbb{N}_+$.

2. **General Classification Conjecture (Section 2, Conjecture 2.2)**: Every solution $f : \mathbb{N}_+ \to \mathbb{C}$ for any $k \in \mathbb{N}_+$ belongs globally to family (1), family (2), or family (3).

3. **Unconditional Resolution for $k \in \{2, 3, 4, 5\}$ (Sections 3–6)**: For each $k \in \{2, 3, 4, 5\}$, polynomial elimination from small quadratic representations restricts $f(1)$ to $\{0, 1, -1, \frac{1}{k+1}, -\frac{1}{k+1}\}$, forcing every solution on $1 \le n \le A(k)$ into one of the three families and thereby establishing Conjecture 2.2 for $k = 2, 3, 4, 5$ (Theorems 3.4, 4.4, 5.4, and 6.4).

---

## Scope & Mathematical Boundaries

- **Formalized under standard Lean axioms**:
  - Self-contained definitions and Section 2 infrastructure in `Papers.arxiv_1606_05039.Threshold`: the functional equation Eq. (2.1), positive-integer quadratic representation predicate, pointwise solution families, threshold bound $A(k)$, Brahmagupta–Fibonacci four-square identities Eqs. (2.2)–(2.3), full strong-induction proof of Theorem 2.1 for all $k \ge 2$, open conjecture predicate Conjecture 2.2 (`conjecture202At`, `conjecture202`), and converse proofs showing that every function in families (1)–(3) (including arbitrary sign choices on unrepresented positive integers) is a genuine solution.
  - All formalizable theorems, lemmas, and corollaries in Sections 2–6 of `arXiv:1606.05039v1`: Theorem 2.1, Conjecture 2.2, Lemmas 3.1–3.2, Corollary 3.3, Theorem 3.4, Lemmas 4.1–4.2, Corollary 4.3, Theorem 4.4, Lemmas 5.1–5.2, Corollary 5.3, Theorem 5.4, Lemmas 6.1–6.2, Corollary 6.3, and Theorem 6.4, plus intended-domain non-vacuity witnesses (`section6_nonvacuity`).
- **Open Problems & Informal Remarks**:
  - Section 1 (introduction) and Section 7 (closing remarks citing Bašić's 2014 theorem for $k = 1$ and posing the open question of extending the polynomial formulas to $k \ge 6$) contain historical background and open questions rather than formal statements. Conjecture 2.2 (`conjecture202`) for general $k \ge 6$ remains an open mathematical conjecture and is formalized as a `Prop` predicate.
- **Source Discrepancies**:
  - Three minor proof-step and labeling discrepancies in the preprint (none affecting any theorem statement) are documented in `## Formalization Notes` alongside Lean counterexamples and repaired proofs.

---

## Module Correspondence

| Source Section / Results | Lean Module | Key Declarations (`Papers.arxiv_1606_05039`) |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2.1)–(2.7), Theorem 2.1, Conjecture 2.2) | [`Threshold.lean`](Papers/arxiv_1606_05039/Threshold.lean) | `satisfiesQuadFormEq`, `IsQuadFormRepresented`, `IsQuadFormZeroAt`, `IsQuadFormLinearAt`, `IsQuadFormReciprocalAt`, `thresholdA`, `brahmaguptaIdentity`, `functionalEqBrahmagupta`, `theorem201`, `theorem201_or`, `conjecture202At`, `conjecture202`, `satisfiesQuadFormEq_zero`, `satisfiesQuadFormEq_of_linear`, `satisfiesQuadFormEq_of_reciprocal`, `satisfiesQuadFormEq_signedLinear`, `subcase22_unit_b_counterexample`, `subcase22_eq207_repaired` |
| Section 3, $k = 2$ (Lemmas 3.1–3.2, Corollary 3.3, Theorem 3.4) | [`CaseTwo.lean`](Papers/arxiv_1606_05039/CaseTwo.lean) | `lemma302`, `lemma303`, `corollary304`, `theorem301` |
| Section 4, $k = 3$ (Lemmas 4.1–4.2, Corollary 4.3, Theorem 4.4) | [`CaseThreeFour.lean`](Papers/arxiv_1606_05039/CaseThreeFour.lean) | `lemma402`, `lemma403`, `corollary404`, `theorem401` |
| Section 5, $k = 4$ (Lemmas 5.1–5.2, Corollary 5.3, Theorem 5.4) | [`CaseThreeFour.lean`](Papers/arxiv_1606_05039/CaseThreeFour.lean) | `lemma502`, `lemma503`, `corollary504`, `theorem501` |
| Section 6, $k = 5$ (Lemmas 6.1–6.2, Corollary 6.3, Theorem 6.4) | [`CaseFive.lean`](Papers/arxiv_1606_05039/CaseFive.lean) | `lemma602`, `lemma603`, `corollary604`, `theorem601`, `eq608_counterexample`, `eq608_repaired`, `section6_nonvacuity` |
| Top-Level Export | [`Umbrella.lean`](Papers/arxiv_1606_05039/Umbrella.lean) | Re-exports all modules and `classification_cases_two_to_five` |

---

## Building

From the package root:

```bash
lake build
```
