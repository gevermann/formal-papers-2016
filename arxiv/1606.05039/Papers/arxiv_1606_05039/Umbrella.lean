module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Yafei Chen, Pingzhi Yuan, and
   Jieqin Shen, "A characterization of arithmetic functions satisfying
   $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$", arXiv:1606.05039v1,
   https://arxiv.org/abs/1606.05039.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1606_05039.Threshold
public import Papers.arxiv_1606_05039.CaseTwo
public import Papers.arxiv_1606_05039.CaseThreeFour
public import Papers.arxiv_1606_05039.CaseFive

/-!
# Formalization of `arXiv:1606.05039v1`

Formalization in Lean 4 of Lihua You, Yafei Chen, Pingzhi Yuan, and Jieqin Shen,
*"A characterization of arithmetic functions satisfying $f(u^{2}+kv^{2})=f^{2}(u)+kf^{2}(v)$"*
(`arXiv:1606.05039v1`, `https://arxiv.org/abs/1606.05039`, CC BY 4.0).

## Scope and Results

For a positive integer parameter $k \in \mathbb{N}_+$, consider arithmetic functions
$f : \mathbb{N}_+ \to \mathbb{C}$ satisfying
$$f(u^2 + k v^2) = f(u)^2 + k f(v)^2 \qquad (u, v \in \mathbb{N}_+).$$

All formalizable theorems, lemmas, and corollaries in Sections 2--6 of the preprint are formalized
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Papers.arxiv_1606_05039.Threshold`)**:
  - Four-square Brahmagupta--Fibonacci identity (Eq. (2.2)) and functional equation consequence
    (Eq. (2.3)) (`brahmaguptaIdentity`, `functionalEqBrahmagupta`).
  - Threshold extension theorem (Theorem 2.1, `theorem201`, `theorem201_or`): for $k \ge 2$, any
    solution belonging on $1 \le n \le A(k)$ ($6$ for $k = 2$, $7$ for $k = 3$, $2k$ for
    $k \ge 4$) to the zero family, the linear family ($f(n) = n$ when $n = u^2 + k v^2$,
    $f(n) = \pm n$ otherwise), or the reciprocal family ($f(n) = 1 / (k + 1)$ when
    $n = u^2 + k v^2$, $f(n) = \pm 1 / (k + 1)$ otherwise) belongs to that same family for all
    $n \in \mathbb{N}_+$.
  - General classification conjecture (Conjecture 2.2, `conjecture202At`, `conjecture202`) and
    converse solution-family validity (`satisfiesQuadFormEq_zero`,
    `satisfiesQuadFormEq_of_linear`, `satisfiesQuadFormEq_of_reciprocal`,
    `satisfiesQuadFormEq_signedLinear`).
- **Section 3 (`Papers.arxiv_1606_05039.CaseTwo`)**:
  - Unconditional proof of Conjecture 2.2 for $k = 2$ (Lemmas 3.1--3.2, Corollary 3.3,
    Theorem 3.4: `lemma302`, `lemma303`, `corollary304`, `theorem301`).
- **Sections 4--5 (`Papers.arxiv_1606_05039.CaseThreeFour`)**:
  - Unconditional proofs of Conjecture 2.2 for $k = 3$ (Lemmas 4.1--4.2, Corollary 4.3,
    Theorem 4.4: `lemma402`, `lemma403`, `corollary404`, `theorem401`) and $k = 4$
    (Lemmas 5.1--5.2, Corollary 5.3, Theorem 5.4: `lemma502`, `lemma503`, `corollary504`,
    `theorem501`).
- **Section 6 (`Papers.arxiv_1606_05039.CaseFive`)**:
  - Unconditional proof of Conjecture 2.2 for $k = 5$ (Lemmas 6.1--6.2, Corollary 6.3,
    Theorem 6.4: `lemma602`, `lemma603`, `corollary604`, `theorem601`), together with
    intended-domain non-vacuity witnesses (`section6_nonvacuity`).

Sections 1 and 7 of the preprint contain historical background, a citation to Ba\v{s}i\'{c}'s 2014
result for $k = 1$, and open questions for $k \ge 6$. Conjecture 2.2 for general $k \ge 6$ remains
an open problem and is formalized as the predicate `conjecture202`.

## Formalization Notes

Two minor proof-step discrepancies (in the proof of Theorem 2.1, Eq. (2.7), and in the proof of
Lemma 6.2, Eqs. (6.8)--(6.9)) and one editorial label transposition in `arXiv:1606.05039v1` are
documented in `README.md` under `## Formalization Notes`, with explicit Lean counterexamples and
repaired proofs (`subcase22_unit_b_counterexample`, `subcase22_eq207_repaired`,
`eq608_counterexample`, and `eq608_repaired`). None affects the truth of any theorem, lemma, or
corollary in the paper.
-/

public section

namespace Papers.arxiv_1606_05039

/-- Combined classification theorem for `k ∈ {2, 3, 4, 5}` (Theorems 3.4, 4.4, 5.4, and 6.4):
every solution `f : ℕ+ → ℂ` of `f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2` for
`k = 2, 3, 4, 5` belongs globally to the zero family, the linear family, or the reciprocal
family. -/
theorem classification_cases_two_to_five :
    conjecture202At 2 ∧ conjecture202At 3 ∧ conjecture202At 4 ∧ conjecture202At 5 :=
  ⟨theorem301, theorem401, theorem501, theorem601⟩

end Papers.arxiv_1606_05039
