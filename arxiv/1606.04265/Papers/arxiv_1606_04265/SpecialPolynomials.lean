module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Subuhi Khan and Mumtaz Riyasat,
"Determinant approach to the 2-Iterated q-Appell and mixed type q-Appell polynomials",
arXiv:1606.04265 (v1), https://arxiv.org/abs/1606.04265.
Original paper copyright (c) 2016 Subuhi Khan and Mumtaz Riyasat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1606_04265.IteratedQAppell

/-!
# Special 2-Iterated and Mixed-Type $q$-Appell Polynomials and Determinant Formulas

This module formalizes the concrete $q$-Appell, 2-iterated $q$-Appell, and mixed-type $q$-Appell
polynomial and number families together with their determinant representations from Sections 1–3 of
Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the 2-Iterated $q$-Appell and mixed type
$q$-Appell polynomials"* (`arXiv:1606.04265v1`):

1. **Reciprocal sequences and base $q$-Appell families**: defines the reciprocal sequences
   `Papers.«arxiv-1606.04265».qBernoulliRecipSeq`, `Papers.«arxiv-1606.04265».qEulerRecipSeq`, and
   `Papers.«arxiv-1606.04265».qGenocchiDetRecipSeq` and constructs the $q$-Bernoulli, $q$-Euler,
   and $q$-Genocchi numbers and polynomials (under both the generating-function convention of Table
   1 III and the normalized determinant convention of Definition 3.3), establishing their
   $q$-binomial
   series expansions, monicity, exact natural degree, $q$-Appell differential property, and
   reciprocal convolution identities.
2. **2-iterated $q$-Appell polynomials and numbers**: defines the 2-iterated $q$-Bernoulli,
   2-iterated $q$-Euler, and 2-iterated $q$-Genocchi polynomials and numbers, proving their
   $q$-binomial series expansions, constant-term evaluations, monicity, exact degree $n$, and
   $q$-Appell structure.
3. **Mixed-type $q$-special polynomials, numbers, and $q$-umbral commutativity**: defines all mixed
   combinations ($q$-Bernoulli–Euler, $q$-Euler–Bernoulli, $q$-Bernoulli–Genocchi,
   $q$-Genocchi–Bernoulli, $q$-Euler–Genocchi, and $q$-Genocchi–Euler polynomials and numbers),
   proves their series expansions, and establishes commutativity under swapping the two component
   families.
4. **Determinant formulas**: establishes the $(n + 1) \times (n + 1)$ Hessenberg determinant
   identities without leading denominator factors ($\beta_{0, q} = 1$) for the nine normalized base,
   2-iterated, and mixed $q$-Appell polynomial families and their corresponding number sequences at
   $x = 0$ (in `Papers.«arxiv-1606.04265».SpecialDeterminants`).

## Main declarations

* Reciprocal sequences:
  `Papers.«arxiv-1606.04265».qBernoulliRecipSeq`, `Papers.«arxiv-1606.04265».qEulerRecipSeq`,
  `Papers.«arxiv-1606.04265».qGenocchiDetRecipSeq`.
* Base $q$-Appell numbers and polynomials:
  `Papers.«arxiv-1606.04265».qBernoulliNum`, `Papers.«arxiv-1606.04265».qBernoulliPoly`,
  `Papers.«arxiv-1606.04265».qEulerNum`, `Papers.«arxiv-1606.04265».qEulerPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiEgfNum`, `Papers.«arxiv-1606.04265».qGenocchiEgfPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_succ`,
  `Papers.«arxiv-1606.04265».qGenocchiDetNum`, `Papers.«arxiv-1606.04265».qGenocchiDetPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiEgfNum_zero_ne_qGenocchiDetNum_zero`,
  `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_zero_ne_qGenocchiDetPoly_zero`.
* 2-iterated $q$-Appell polynomials and numbers:
  `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly`,
  `Papers.«arxiv-1606.04265».iteratedQBernoulliNum`,
  `Papers.«arxiv-1606.04265».iteratedQEulerPoly`, `Papers.«arxiv-1606.04265».iteratedQEulerNum`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfNum`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiDetNum`.
* Mixed-type $q$-Appell polynomials, numbers, and commutativity:
  `Papers.«arxiv-1606.04265».qBernoulliEulerPoly`,
  `Papers.«arxiv-1606.04265».qEulerBernoulliPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliEulerNum`, `Papers.«arxiv-1606.04265».qEulerBernoulliNum`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfNum`,
  `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfNum`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum`,
  `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetNum`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiEulerEgfPoly`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiEgfNum`,
  `Papers.«arxiv-1606.04265».qGenocchiEulerEgfNum`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiEulerDetPoly`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum`,
  `Papers.«arxiv-1606.04265».qGenocchiEulerDetNum`,
  `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_eq_qEulerBernoulliPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_eq_qGenocchiBernoulliEgfPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_eq_qGenocchiBernoulliDetPoly`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_eq_qGenocchiEulerEgfPoly`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_eq_qGenocchiEulerDetPoly`,
  `Papers.«arxiv-1606.04265».qBernoulliEulerNum_eq_qEulerBernoulliNum`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfNum_eq_qGenocchiBernoulliEgfNum`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum_eq_qGenocchiBernoulliDetNum`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiEgfNum_eq_qGenocchiEulerEgfNum`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum_eq_qGenocchiEulerDetNum`.
* Determinant representations (in `Papers.arxiv_1606_04265.SpecialDeterminants`):
  `Papers.«arxiv-1606.04265».qBernoulliPoly_eq_det`, `Papers.«arxiv-1606.04265».qEulerPoly_eq_det`,
  `Papers.«arxiv-1606.04265».qGenocchiDetPoly_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQEulerPoly_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_eq_det`,
  `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_eq_det`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_eq_det`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_eq_det`,
  `Papers.«arxiv-1606.04265».qBernoulliNum_eq_det`, `Papers.«arxiv-1606.04265».qEulerNum_eq_det`,
  `Papers.«arxiv-1606.04265».qGenocchiDetNum_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQBernoulliNum_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQEulerNum_eq_det`,
  `Papers.«arxiv-1606.04265».iteratedQGenocchiDetNum_eq_det`,
  `Papers.«arxiv-1606.04265».qBernoulliEulerNum_eq_det`,
  `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum_eq_det`,
  `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum_eq_det`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 1, Table 1 (I–III, lines 129–168):
    `Papers.«arxiv-1606.04265».qBernoulliNum`, `Papers.«arxiv-1606.04265».qBernoulliPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».eval_qBernoulliPoly`, `Papers.«arxiv-1606.04265».qEulerNum`,
    `Papers.«arxiv-1606.04265».qEulerPoly`, `Papers.«arxiv-1606.04265».qEulerPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».eval_qEulerPoly`, `Papers.«arxiv-1606.04265».qGenocchiEgfNum`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly`, `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_succ`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».eval_qGenocchiEgfPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiDetNum`, `Papers.«arxiv-1606.04265».qGenocchiDetPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiDetPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».eval_qGenocchiDetPoly`.
  - Section 2, Table 2 (I–III, lines 278–325):
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_eq_sum`.
  - Section 2, Table 3 (I–III, lines 334–378) and Remark 2.4, eq. (2.11) (lines 382–388):
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly`,
    `Papers.«arxiv-1606.04265».qEulerBernoulliPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerBernoulliPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerEgfPoly`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerEgfPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerDetPoly`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerDetPoly_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_eq_qEulerBernoulliPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_eq_qGenocchiBernoulliEgfPoly`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_eq_qGenocchiBernoulliDetPoly`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_eq_qGenocchiEulerEgfPoly`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_eq_qGenocchiEulerDetPoly`.
  - Section 2, Table 4 (I–III, lines 405–426):
    `Papers.«arxiv-1606.04265».iteratedQBernoulliNum`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliNum_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQEulerNum`,
    `Papers.«arxiv-1606.04265».iteratedQEulerNum_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfNum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfNum_eq_sum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetNum`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetNum_eq_sum`.
  - Section 2, Table 5 (I–III, lines 436–456) and Note, eq. (2.13) (lines 460–465):
    `Papers.«arxiv-1606.04265».qBernoulliEulerNum`,
    `Papers.«arxiv-1606.04265».qEulerBernoulliNum`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerBernoulliNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfNum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfNum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliEgfNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetNum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiBernoulliDetNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfNum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerEgfNum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerEgfNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerDetNum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qGenocchiEulerDetNum_eq_sum`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerNum_eq_qEulerBernoulliNum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfNum_eq_qGenocchiBernoulliEgfNum`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum_eq_qGenocchiBernoulliDetNum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfNum_eq_qGenocchiEulerEgfNum`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum_eq_qGenocchiEulerDetNum`.
  - Section 3, Remark 3.1 and Definitions 3.1–3.3, eqs. (3.12)–(3.14) (lines 615–688):
    `Papers.«arxiv-1606.04265».qBernoulliRecipSeq`, `Papers.«arxiv-1606.04265».qEulerRecipSeq`,
    `Papers.«arxiv-1606.04265».qGenocchiDetRecipSeq`,
    `Papers.«arxiv-1606.04265».qBernoulliPoly_eq_det`,
    `Papers.«arxiv-1606.04265».qEulerPoly_eq_det`,
    `Papers.«arxiv-1606.04265».qGenocchiDetPoly_eq_det`.
  - Section 3, Remark 3.2 and Definitions 3.4–3.6, eqs. (3.15)–(3.17) (lines 691–762):
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_eq_det`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_eq_det`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_eq_det`.
  - Section 3, Definitions 3.7–3.9, eqs. (3.18)–(3.20) (lines 766–830):
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_eq_det`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_eq_det`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_eq_det`.
  - Section 3, Remarks 3.3–3.4 (lines 832–838):
    `Papers.«arxiv-1606.04265».qBernoulliNum_eq_det`, `Papers.«arxiv-1606.04265».qEulerNum_eq_det`,
    `Papers.«arxiv-1606.04265».qGenocchiDetNum_eq_det`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliNum_eq_det`,
    `Papers.«arxiv-1606.04265».iteratedQEulerNum_eq_det`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetNum_eq_det`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerNum_eq_det`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetNum_eq_det`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetNum_eq_det`.

## Formalization notes

* **Section 1, Table 1 III vs. Section 3, Definitions 3.3, 3.6, 3.8, 3.9 (`arXiv:1606.04265v1`,
  lines 160–165 and 667–830) — convention discrepancy for $q$-Genocchi polynomials and numbers**:
  Table 1 III specifies the generating function $A_q(t) = \frac{2 t}{e_q(t) + 1}$, which vanishes at
  $t = 0$ so that $G_{0, q} = 0 \ne 1$ and $G_{n + 1, q}(x) = [n + 1]_q E_{n, q}(x)$ has degree $n$
  rather than $n + 1$ (likewise $G_{0, q}^{[2]}(x) = G_{1, q}^{[2]}(x) = 0$ in Table 2 III). By
  contrast, Definition 3.3 defines $G_{n, q}(x)$ as a normalized monic degree-$n$ $q$-Appell
  sequence via the determinant with $\beta_{0, q} = 1$ and $\beta_{i, q} = \frac{1}{2 [i + 1]_q}$
  for $i \ge 1$ (giving $G_{0, q}(x) = 1$). Both conventions are formalized explicitly side-by-side
  (`*Egf*` for the generating-function convention of Tables 1–5 and `*Det*` for the normalized
  determinant convention of Definitions 3.3, 3.6, 3.8, and 3.9), with the discrepancy at $n = 0$
  recorded in `Papers.«arxiv-1606.04265».qGenocchiEgfNum_zero_ne_qGenocchiDetNum_zero` and
  `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_zero_ne_qGenocchiDetPoly_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial Matrix QCalculus
open scoped Polynomial

/-! ### Reciprocal sequences -/

/-- Reciprocal coefficient sequence $\beta_{0, q} = 1$, $\beta_{k + 1, q} = \frac{1}{2}$ defining
the $q$-Euler numbers and polynomials over a field `K`. -/
noncomputable def qEulerRecipSeq (K : Type*) [Field K] : ℕ → K
  | 0 => 1
  | _ + 1 => 1 / 2

theorem qEulerRecipSeq_def (K : Type*) [Field K] (k : ℕ) :
    qEulerRecipSeq K k = if k = 0 then 1 else 1 / 2 := by cases k <;> rfl

@[simp, grind =] theorem qEulerRecipSeq_zero (K : Type*) [Field K] : qEulerRecipSeq K 0 = 1 := rfl
@[simp, grind =] theorem qEulerRecipSeq_succ (K : Type*) [Field K] (k : ℕ) :
    qEulerRecipSeq K (k + 1) = 1 / 2 := rfl

section SpecialFamilies

variable {K : Type*} [Field K]

/-- Reciprocal coefficient sequence $\beta_{k, q} = \frac{1}{[k + 1]_q}$ defining the $q$-Bernoulli
numbers and polynomials over a field `K`. -/
noncomputable def qBernoulliRecipSeq (q : K) (k : ℕ) : K := 1 / QAnalogue.qInt q (k + 1)

theorem qBernoulliRecipSeq_def (q : K) (k : ℕ) :
    qBernoulliRecipSeq q k = 1 / QAnalogue.qInt q (k + 1) := rfl

@[simp, grind =] theorem qBernoulliRecipSeq_zero (q : K) : qBernoulliRecipSeq q 0 = 1 := by
  simp [qBernoulliRecipSeq_def]

theorem qBernoulliRecipSeq_succ (q : K) (k : ℕ) :
    qBernoulliRecipSeq q (k + 1) = 1 / QAnalogue.qInt q (k + 2) := rfl

/-- Reciprocal coefficient sequence $\beta_{0, q} = 1$,
$\beta_{k + 1, q} = \frac{1}{2 [k + 2]_q}$ defining the normalized determinant $q$-Genocchi numbers
and polynomials over a field `K`. -/
noncomputable def qGenocchiDetRecipSeq (q : K) : ℕ → K
  | 0 => 1
  | k + 1 => 1 / (2 * QAnalogue.qInt q (k + 2))

theorem qGenocchiDetRecipSeq_def (q : K) (k : ℕ) :
    qGenocchiDetRecipSeq q k = if k = 0 then 1 else 1 / (2 * QAnalogue.qInt q (k + 1)) := by
  cases k <;> rfl

@[simp, grind =] theorem qGenocchiDetRecipSeq_zero (q : K) : qGenocchiDetRecipSeq q 0 = 1 := rfl
@[simp, grind =] theorem qGenocchiDetRecipSeq_succ (q : K) (k : ℕ) :
    qGenocchiDetRecipSeq q (k + 1) = 1 / (2 * QAnalogue.qInt q (k + 2)) := rfl

/-! ### Base $q$-Appell numbers and polynomials -/

/-- The $q$-Bernoulli numbers $B_{n, q}$ over a field `K`, defined as the $q$-binomial reciprocal
sequence of $\beta_{k, q} = \frac{1}{[k + 1]_q}$. -/
noncomputable def qBernoulliNum (q : K) : ℕ → K := qReciprocalSeq q (qBernoulliRecipSeq q) 1

theorem qBernoulliNum_def (q : K) : qBernoulliNum q = qReciprocalSeq q (qBernoulliRecipSeq q) 1 :=
  rfl

/-- The $q$-Bernoulli polynomials $B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} x^{n - k}$
over a field `K`. -/
noncomputable def qBernoulliPoly (q : K) : ℕ → K[X] := qAppellSeq q (qBernoulliNum q)

theorem qBernoulliPoly_def (q : K) : qBernoulliPoly q = qAppellSeq q (qBernoulliNum q) := rfl

@[simp, grind =] theorem qBernoulliNum_zero (q : K) : qBernoulliNum q 0 = 1 := by
  simp [qBernoulliNum_def]

@[simp, grind =] theorem qBernoulliPoly_zero (q : K) : qBernoulliPoly q 0 = 1 := by
  simp [qBernoulliPoly_def]

@[simp, grind =] theorem eval_zero_qBernoulliPoly (q : K) (n : ℕ) :
    (qBernoulliPoly q n).eval 0 = qBernoulliNum q n := by simp [qBernoulliPoly_def]

/-- Series expansion $B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} x^{n - k}$ of the
$q$-Bernoulli polynomials in `K[X]`. -/
theorem qBernoulliPoly_eq_sum (q : K) (n : ℕ) :
    qBernoulliPoly q n =
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * qBernoulliNum q k) * X ^ (n - k) := by
  rw [qBernoulliPoly_def, qAppellSeq_def]

/-- Pointwise evaluation $B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} x^{n - k}$ of the
$q$-Bernoulli polynomials at `x : K`. -/
theorem eval_qBernoulliPoly (q : K) (n : ℕ) (x : K) :
    (qBernoulliPoly q n).eval x =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * qBernoulliNum q k * x ^ (n - k) := by
  rw [qBernoulliPoly_def, eval_qAppellSeq]

/-- The $q$-Bernoulli polynomials form a $q$-Appell polynomial sequence. -/
theorem isQAppell_qBernoulliPoly (q : K) : IsQAppell q (qBernoulliPoly q) := by
  rw [qBernoulliPoly_def]; exact isQAppell_qAppellSeq q (qBernoulliNum_zero q)

/-- Every $q$-Bernoulli polynomial $B_{n, q}(x)$ is monic. -/
theorem monic_qBernoulliPoly (q : K) (n : ℕ) : (qBernoulliPoly q n).Monic := by
  rw [qBernoulliPoly_def]; exact monic_qAppellSeq q (qBernoulliNum_zero q) n

/-- Every $q$-Bernoulli polynomial $B_{n, q}(x)$ has exact natural degree `n`. -/
theorem natDegree_qBernoulliPoly (q : K) (n : ℕ) : (qBernoulliPoly q n).natDegree = n := by
  rw [qBernoulliPoly_def]; exact natDegree_qAppellSeq_of_eq_one q (qBernoulliNum_zero q) n

/-- Right $q$-binomial convolution identity between `qBernoulliNum` and `qBernoulliRecipSeq`. -/
theorem qBinomConv_qBernoulliNum_recip (q : K) :
    qBinomConv q (qBernoulliNum q) (qBernoulliRecipSeq q) = qDeltaSeq K := by
  rw [qBernoulliNum_def]; exact qReciprocalSeq_qBinomConv q (by simp)

/-- Left $q$-binomial convolution identity between `qBernoulliRecipSeq` and `qBernoulliNum`. -/
theorem qBinomConv_recip_qBernoulliNum (q : K) :
    qBinomConv q (qBernoulliRecipSeq q) (qBernoulliNum q) = qDeltaSeq K := by
  rw [qBernoulliNum_def]; exact qBinomConv_qReciprocalSeq q (by simp)

/-- The $q$-Euler numbers $E_{n, q}$ over a field `K`, defined as the $q$-binomial reciprocal
sequence of `qEulerRecipSeq K`. -/
noncomputable def qEulerNum (q : K) : ℕ → K := qReciprocalSeq q (qEulerRecipSeq K) 1

theorem qEulerNum_def (q : K) : qEulerNum q = qReciprocalSeq q (qEulerRecipSeq K) 1 := rfl

/-- The $q$-Euler polynomials $E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} x^{n - k}$ over
a field `K`. -/
noncomputable def qEulerPoly (q : K) : ℕ → K[X] := qAppellSeq q (qEulerNum q)

theorem qEulerPoly_def (q : K) : qEulerPoly q = qAppellSeq q (qEulerNum q) := rfl

@[simp, grind =] theorem qEulerNum_zero (q : K) : qEulerNum q 0 = 1 := by simp [qEulerNum_def]
@[simp, grind =] theorem qEulerPoly_zero (q : K) : qEulerPoly q 0 = 1 := by simp [qEulerPoly_def]

@[simp, grind =] theorem eval_zero_qEulerPoly (q : K) (n : ℕ) :
    (qEulerPoly q n).eval 0 = qEulerNum q n := by simp [qEulerPoly_def]

/-- Series expansion $E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} x^{n - k}$ of the
$q$-Euler polynomials in `K[X]`. -/
theorem qEulerPoly_eq_sum (q : K) (n : ℕ) :
    qEulerPoly q n =
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * qEulerNum q k) * X ^ (n - k) := by
  rw [qEulerPoly_def, qAppellSeq_def]

/-- Pointwise evaluation $E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} x^{n - k}$ of the
$q$-Euler polynomials at `x : K`. -/
theorem eval_qEulerPoly (q : K) (n : ℕ) (x : K) :
    (qEulerPoly q n).eval x =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * qEulerNum q k * x ^ (n - k) := by
  rw [qEulerPoly_def, eval_qAppellSeq]

/-- The $q$-Euler polynomials form a $q$-Appell polynomial sequence. -/
theorem isQAppell_qEulerPoly (q : K) : IsQAppell q (qEulerPoly q) := by
  rw [qEulerPoly_def]; exact isQAppell_qAppellSeq q (qEulerNum_zero q)

/-- Every $q$-Euler polynomial $E_{n, q}(x)$ is monic. -/
theorem monic_qEulerPoly (q : K) (n : ℕ) : (qEulerPoly q n).Monic := by
  rw [qEulerPoly_def]; exact monic_qAppellSeq q (qEulerNum_zero q) n

/-- Every $q$-Euler polynomial $E_{n, q}(x)$ has exact natural degree `n`. -/
theorem natDegree_qEulerPoly (q : K) (n : ℕ) : (qEulerPoly q n).natDegree = n := by
  rw [qEulerPoly_def]; exact natDegree_qAppellSeq_of_eq_one q (qEulerNum_zero q) n

/-- Right $q$-binomial convolution identity between `qEulerNum` and `qEulerRecipSeq`. -/
theorem qBinomConv_qEulerNum_recip (q : K) :
    qBinomConv q (qEulerNum q) (qEulerRecipSeq K) = qDeltaSeq K := by
  rw [qEulerNum_def]; exact qReciprocalSeq_qBinomConv q (by simp)

/-- Left $q$-binomial convolution identity between `qEulerRecipSeq` and `qEulerNum`. -/
theorem qBinomConv_recip_qEulerNum (q : K) :
    qBinomConv q (qEulerRecipSeq K) (qEulerNum q) = qDeltaSeq K := by
  rw [qEulerNum_def]; exact qBinomConv_qReciprocalSeq q (by simp)

/-- The generating-function $q$-Genocchi numbers $G_{n, q}$ defined by
$\sum_{n = 0}^\infty G_{n, q} \frac{t^n}{[n]_q!} = \frac{2 t}{e_q(t) + 1}$, i.e. $G_{0, q} = 0$ and
$G_{n + 1, q} = [n + 1]_q E_{n, q}$. -/
noncomputable def qGenocchiEgfNum (q : K) : ℕ → K
  | 0 => 0
  | n + 1 => QAnalogue.qInt q (n + 1) * qEulerNum q n

@[simp, grind =] theorem qGenocchiEgfNum_zero (q : K) : qGenocchiEgfNum q 0 = 0 := rfl
@[simp, grind =] theorem qGenocchiEgfNum_succ (q : K) (n : ℕ) :
    qGenocchiEgfNum q (n + 1) = QAnalogue.qInt q (n + 1) * qEulerNum q n := rfl

/-- The generating-function $q$-Genocchi polynomials
$G_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} x^{n - k}$ associated to `qGenocchiEgfNum`. -/
noncomputable def qGenocchiEgfPoly (q : K) : ℕ → K[X] := qAppellSeq q (qGenocchiEgfNum q)

theorem qGenocchiEgfPoly_def (q : K) : qGenocchiEgfPoly q = qAppellSeq q (qGenocchiEgfNum q) := rfl

@[simp, grind =] theorem qGenocchiEgfPoly_zero (q : K) : qGenocchiEgfPoly q 0 = 0 := by
  simp [qGenocchiEgfPoly_def]

/-- Shift identity $G_{n + 1, q}(x) = [n + 1]_q E_{n, q}(x)$ relating the generating-function
$q$-Genocchi polynomials to the $q$-Euler polynomials. -/
theorem qGenocchiEgfPoly_succ (q : K) (n : ℕ) :
    qGenocchiEgfPoly q (n + 1) = C (QAnalogue.qInt q (n + 1)) * qEulerPoly q n := by
  rw [qGenocchiEgfPoly_def, qAppellSeq_def, Finset.sum_range_succ']
  simp only [qGenocchiEgfNum_zero, mul_zero, map_zero, zero_mul, add_zero, qGenocchiEgfNum_succ,
    Nat.succ_sub_succ_eq_sub]
  rw [qEulerPoly_def, qAppellSeq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc (QAnalogue.qBinom q (n + 1) (k + 1)), QAnalogue.qBinom_succ_mul_qInt q n k,
    mul_assoc (QAnalogue.qInt q (n + 1)), C_mul, mul_assoc]

@[simp, grind =] theorem eval_zero_qGenocchiEgfPoly (q : K) (n : ℕ) :
    (qGenocchiEgfPoly q n).eval 0 = qGenocchiEgfNum q n := by simp [qGenocchiEgfPoly_def]

/-- Series expansion $G_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} x^{n - k}$ of the
generating-function $q$-Genocchi polynomials in `K[X]`. -/
theorem qGenocchiEgfPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiEgfNum q k) * X ^ (n - k) := by
  rw [qGenocchiEgfPoly_def, qAppellSeq_def]

/-- Pointwise evaluation of the generating-function $q$-Genocchi polynomials at `x : K`. -/
theorem eval_qGenocchiEgfPoly (q : K) (n : ℕ) (x : K) :
    (qGenocchiEgfPoly q n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiEgfNum q k * x ^ (n - k) := by
  rw [qGenocchiEgfPoly_def, eval_qAppellSeq]

/-- The normalized determinant $q$-Genocchi numbers over a field `K`, defined as the $q$-binomial
reciprocal sequence of `qGenocchiDetRecipSeq q`. -/
noncomputable def qGenocchiDetNum (q : K) : ℕ → K := qReciprocalSeq q (qGenocchiDetRecipSeq q) 1

theorem qGenocchiDetNum_def (q : K) :
    qGenocchiDetNum q = qReciprocalSeq q (qGenocchiDetRecipSeq q) 1 := rfl

/-- The normalized determinant $q$-Genocchi polynomials
$G_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} x^{n - k}$ associated to `qGenocchiDetNum`. -/
noncomputable def qGenocchiDetPoly (q : K) : ℕ → K[X] := qAppellSeq q (qGenocchiDetNum q)

theorem qGenocchiDetPoly_def (q : K) : qGenocchiDetPoly q = qAppellSeq q (qGenocchiDetNum q) := rfl

@[simp, grind =] theorem qGenocchiDetNum_zero (q : K) : qGenocchiDetNum q 0 = 1 := by
  simp [qGenocchiDetNum_def]

@[simp, grind =] theorem qGenocchiDetPoly_zero (q : K) : qGenocchiDetPoly q 0 = 1 := by
  simp [qGenocchiDetPoly_def]

@[simp, grind =] theorem eval_zero_qGenocchiDetPoly (q : K) (n : ℕ) :
    (qGenocchiDetPoly q n).eval 0 = qGenocchiDetNum q n := by simp [qGenocchiDetPoly_def]

/-- Series expansion of the normalized determinant $q$-Genocchi polynomials in `K[X]`. -/
theorem qGenocchiDetPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiDetNum q k) * X ^ (n - k) := by
  rw [qGenocchiDetPoly_def, qAppellSeq_def]

/-- Pointwise evaluation of the normalized determinant $q$-Genocchi polynomials at `x : K`. -/
theorem eval_qGenocchiDetPoly (q : K) (n : ℕ) (x : K) :
    (qGenocchiDetPoly q n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiDetNum q k * x ^ (n - k) := by
  rw [qGenocchiDetPoly_def, eval_qAppellSeq]

/-- The normalized determinant $q$-Genocchi polynomials form a $q$-Appell sequence. -/
theorem isQAppell_qGenocchiDetPoly (q : K) : IsQAppell q (qGenocchiDetPoly q) := by
  rw [qGenocchiDetPoly_def]; exact isQAppell_qAppellSeq q (qGenocchiDetNum_zero q)

/-- Every normalized determinant $q$-Genocchi polynomial is monic. -/
theorem monic_qGenocchiDetPoly (q : K) (n : ℕ) : (qGenocchiDetPoly q n).Monic := by
  rw [qGenocchiDetPoly_def]; exact monic_qAppellSeq q (qGenocchiDetNum_zero q) n

/-- Every normalized determinant $q$-Genocchi polynomial of index `n` has exact natural degree `n`.
-/
theorem natDegree_qGenocchiDetPoly (q : K) (n : ℕ) : (qGenocchiDetPoly q n).natDegree = n := by
  rw [qGenocchiDetPoly_def]; exact natDegree_qAppellSeq_of_eq_one q (qGenocchiDetNum_zero q) n

/-- Right $q$-binomial convolution identity between `qGenocchiDetNum` and `qGenocchiDetRecipSeq`. -/
theorem qBinomConv_qGenocchiDetNum_recip (q : K) :
    qBinomConv q (qGenocchiDetNum q) (qGenocchiDetRecipSeq q) = qDeltaSeq K := by
  rw [qGenocchiDetNum_def]; exact qReciprocalSeq_qBinomConv q (by simp)

/-- Left $q$-binomial convolution identity between `qGenocchiDetRecipSeq` and `qGenocchiDetNum`. -/
theorem qBinomConv_recip_qGenocchiDetNum (q : K) :
    qBinomConv q (qGenocchiDetRecipSeq q) (qGenocchiDetNum q) = qDeltaSeq K := by
  rw [qGenocchiDetNum_def]; exact qBinomConv_qReciprocalSeq q (by simp)

/-- At index `0`, the generating-function $q$-Genocchi number `0` differs from the normalized
determinant $q$-Genocchi number `1` over every field `K`. -/
theorem qGenocchiEgfNum_zero_ne_qGenocchiDetNum_zero (q : K) :
    qGenocchiEgfNum q 0 ≠ qGenocchiDetNum q 0 := by simp

/-- At index `0`, the generating-function $q$-Genocchi polynomial `0` differs from the normalized
determinant $q$-Genocchi polynomial `1` over every field `K`. -/
theorem qGenocchiEgfPoly_zero_ne_qGenocchiDetPoly_zero (q : K) :
    qGenocchiEgfPoly q 0 ≠ qGenocchiDetPoly q 0 := by simp

/-! ### 2-iterated $q$-Appell polynomials and numbers -/

/-- The 2-iterated $q$-Bernoulli polynomials
$B_{n, q}^{[2]}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} B_{n - k, q}(x)$ over a field `K`. -/
noncomputable def iteratedQBernoulliPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qBernoulliNum q) (qBernoulliNum q)

theorem iteratedQBernoulliPoly_def (q : K) :
    iteratedQBernoulliPoly q = iteratedQAppellSeq q (qBernoulliNum q) (qBernoulliNum q) := rfl

/-- The 2-iterated $q$-Bernoulli numbers $B_{n, q}^{[2]} := B_{n, q}^{[2]}(0)$ over a field `K`. -/
noncomputable def iteratedQBernoulliNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qBernoulliNum q) (qBernoulliNum q)

theorem iteratedQBernoulliNum_def (q : K) :
    iteratedQBernoulliNum q = iteratedQAppellNum q (qBernoulliNum q) (qBernoulliNum q) := rfl

@[simp, grind =] theorem iteratedQBernoulliPoly_zero (q : K) : iteratedQBernoulliPoly q 0 = 1 := by
  simp [iteratedQBernoulliPoly_def]

@[simp, grind =] theorem iteratedQBernoulliNum_zero (q : K) : iteratedQBernoulliNum q 0 = 1 := by
  simp [iteratedQBernoulliNum_def]

@[simp, grind =] theorem eval_zero_iteratedQBernoulliPoly (q : K) (n : ℕ) :
    (iteratedQBernoulliPoly q n).eval 0 = iteratedQBernoulliNum q n := by
  simp [iteratedQBernoulliPoly_def, iteratedQBernoulliNum_def]

/-- Series expansion $B_{n, q}^{[2]}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} B_{n - k, q}(x)$
of the 2-iterated $q$-Bernoulli polynomials. -/
theorem iteratedQBernoulliPoly_eq_sum (q : K) (n : ℕ) :
    iteratedQBernoulliPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qBernoulliNum q k) * qBernoulliPoly q (n - k) := by
  rw [iteratedQBernoulliPoly_def, iteratedQAppellSeq_def, ← qBernoulliPoly_def]

/-- Series expansion $B_{n, q}^{[2]} = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} B_{n - k, q}$ of the
2-iterated $q$-Bernoulli numbers. -/
theorem iteratedQBernoulliNum_eq_sum (q : K) (n : ℕ) :
    iteratedQBernoulliNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qBernoulliNum q k * qBernoulliNum q (n - k) := by
  rw [iteratedQBernoulliNum_def, iteratedQAppellNum_eq_sum]

/-- The 2-iterated $q$-Bernoulli polynomials form a $q$-Appell sequence. -/
theorem isQAppell_iteratedQBernoulliPoly (q : K) : IsQAppell q (iteratedQBernoulliPoly q) := by
  rw [iteratedQBernoulliPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qBernoulliNum_zero q) (qBernoulliNum_zero q)

/-- Every 2-iterated $q$-Bernoulli polynomial $B_{n, q}^{[2]}(x)$ is monic. -/
theorem monic_iteratedQBernoulliPoly (q : K) (n : ℕ) : (iteratedQBernoulliPoly q n).Monic := by
  rw [iteratedQBernoulliPoly_def]
  exact monic_iteratedQAppellSeq q (qBernoulliNum_zero q) (qBernoulliNum_zero q) n

/-- Every 2-iterated $q$-Bernoulli polynomial $B_{n, q}^{[2]}(x)$ has exact natural degree `n`. -/
theorem natDegree_iteratedQBernoulliPoly (q : K) (n : ℕ) :
    (iteratedQBernoulliPoly q n).natDegree = n := by
  rw [iteratedQBernoulliPoly_def]
  exact natDegree_iteratedQAppellSeq q (qBernoulliNum_zero q) (qBernoulliNum_zero q) n

/-- The 2-iterated $q$-Euler polynomials
$E_{n, q}^{[2]}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} E_{n - k, q}(x)$ over a field `K`. -/
noncomputable def iteratedQEulerPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qEulerNum q) (qEulerNum q)

theorem iteratedQEulerPoly_def (q : K) :
    iteratedQEulerPoly q = iteratedQAppellSeq q (qEulerNum q) (qEulerNum q) := rfl

/-- The 2-iterated $q$-Euler numbers $E_{n, q}^{[2]} := E_{n, q}^{[2]}(0)$ over a field `K`. -/
noncomputable def iteratedQEulerNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qEulerNum q) (qEulerNum q)

theorem iteratedQEulerNum_def (q : K) :
    iteratedQEulerNum q = iteratedQAppellNum q (qEulerNum q) (qEulerNum q) := rfl

@[simp, grind =] theorem iteratedQEulerPoly_zero (q : K) : iteratedQEulerPoly q 0 = 1 := by
  simp [iteratedQEulerPoly_def]

@[simp, grind =] theorem iteratedQEulerNum_zero (q : K) : iteratedQEulerNum q 0 = 1 := by
  simp [iteratedQEulerNum_def]

@[simp, grind =] theorem eval_zero_iteratedQEulerPoly (q : K) (n : ℕ) :
    (iteratedQEulerPoly q n).eval 0 = iteratedQEulerNum q n := by
  simp [iteratedQEulerPoly_def, iteratedQEulerNum_def]

/-- Series expansion $E_{n, q}^{[2]}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} E_{n - k, q}(x)$
of the 2-iterated $q$-Euler polynomials. -/
theorem iteratedQEulerPoly_eq_sum (q : K) (n : ℕ) :
    iteratedQEulerPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qEulerNum q k) * qEulerPoly q (n - k) := by
  rw [iteratedQEulerPoly_def, iteratedQAppellSeq_def, ← qEulerPoly_def]

/-- Series expansion $E_{n, q}^{[2]} = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} E_{n - k, q}$ of the
2-iterated $q$-Euler numbers. -/
theorem iteratedQEulerNum_eq_sum (q : K) (n : ℕ) :
    iteratedQEulerNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qEulerNum q k * qEulerNum q (n - k) := by
  rw [iteratedQEulerNum_def, iteratedQAppellNum_eq_sum]

/-- The 2-iterated $q$-Euler polynomials form a $q$-Appell sequence. -/
theorem isQAppell_iteratedQEulerPoly (q : K) : IsQAppell q (iteratedQEulerPoly q) := by
  rw [iteratedQEulerPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qEulerNum_zero q) (qEulerNum_zero q)

/-- Every 2-iterated $q$-Euler polynomial $E_{n, q}^{[2]}(x)$ is monic. -/
theorem monic_iteratedQEulerPoly (q : K) (n : ℕ) : (iteratedQEulerPoly q n).Monic := by
  rw [iteratedQEulerPoly_def]
  exact monic_iteratedQAppellSeq q (qEulerNum_zero q) (qEulerNum_zero q) n

/-- Every 2-iterated $q$-Euler polynomial $E_{n, q}^{[2]}(x)$ has exact natural degree `n`. -/
theorem natDegree_iteratedQEulerPoly (q : K) (n : ℕ) :
    (iteratedQEulerPoly q n).natDegree = n := by
  rw [iteratedQEulerPoly_def]
  exact natDegree_iteratedQAppellSeq q (qEulerNum_zero q) (qEulerNum_zero q) n

/-- The generating-function 2-iterated $q$-Genocchi polynomials
$G_{n, q}^{[2]}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} G_{n - k, q}(x)$ associated to
`qGenocchiEgfNum`. -/
noncomputable def iteratedQGenocchiEgfPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiEgfNum q) (qGenocchiEgfNum q)

theorem iteratedQGenocchiEgfPoly_def (q : K) :
    iteratedQGenocchiEgfPoly q = iteratedQAppellSeq q (qGenocchiEgfNum q) (qGenocchiEgfNum q) := rfl

/-- The generating-function 2-iterated $q$-Genocchi numbers $G_{n, q}^{[2]} := G_{n, q}^{[2]}(0)$
associated to `qGenocchiEgfNum`. -/
noncomputable def iteratedQGenocchiEgfNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiEgfNum q) (qGenocchiEgfNum q)

theorem iteratedQGenocchiEgfNum_def (q : K) :
    iteratedQGenocchiEgfNum q = iteratedQAppellNum q (qGenocchiEgfNum q) (qGenocchiEgfNum q) := rfl

@[simp, grind =] theorem iteratedQGenocchiEgfPoly_zero (q : K) :
    iteratedQGenocchiEgfPoly q 0 = 0 := by simp [iteratedQGenocchiEgfPoly_def]

@[simp, grind =] theorem iteratedQGenocchiEgfPoly_one (q : K) :
    iteratedQGenocchiEgfPoly q 1 = 0 := by
  rw [iteratedQGenocchiEgfPoly_def, iteratedQAppellSeq_def, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [← qGenocchiEgfPoly_def]

@[simp, grind =] theorem iteratedQGenocchiEgfNum_zero (q : K) :
    iteratedQGenocchiEgfNum q 0 = 0 := by simp [iteratedQGenocchiEgfNum_def]

@[simp, grind =] theorem iteratedQGenocchiEgfNum_one (q : K) :
    iteratedQGenocchiEgfNum q 1 = 0 := by
  rw [iteratedQGenocchiEgfNum_def, iteratedQAppellNum_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

@[simp, grind =] theorem eval_zero_iteratedQGenocchiEgfPoly (q : K) (n : ℕ) :
    (iteratedQGenocchiEgfPoly q n).eval 0 = iteratedQGenocchiEgfNum q n := by
  simp [iteratedQGenocchiEgfPoly_def, iteratedQGenocchiEgfNum_def]

/-- Series expansion of the generating-function 2-iterated $q$-Genocchi polynomials. -/
theorem iteratedQGenocchiEgfPoly_eq_sum (q : K) (n : ℕ) :
    iteratedQGenocchiEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiEgfNum q k) * qGenocchiEgfPoly q (n - k) := by
  rw [iteratedQGenocchiEgfPoly_def, iteratedQAppellSeq_def, ← qGenocchiEgfPoly_def]

/-- Series expansion of the generating-function 2-iterated $q$-Genocchi numbers. -/
theorem iteratedQGenocchiEgfNum_eq_sum (q : K) (n : ℕ) :
    iteratedQGenocchiEgfNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiEgfNum q k * qGenocchiEgfNum q (n - k) := by
  rw [iteratedQGenocchiEgfNum_def, iteratedQAppellNum_eq_sum]

/-- The normalized determinant 2-iterated $q$-Genocchi polynomials associated to `qGenocchiDetNum`.
-/
noncomputable def iteratedQGenocchiDetPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiDetNum q) (qGenocchiDetNum q)

theorem iteratedQGenocchiDetPoly_def (q : K) :
    iteratedQGenocchiDetPoly q = iteratedQAppellSeq q (qGenocchiDetNum q) (qGenocchiDetNum q) := rfl

/-- The normalized determinant 2-iterated $q$-Genocchi numbers associated to `qGenocchiDetNum`. -/
noncomputable def iteratedQGenocchiDetNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiDetNum q) (qGenocchiDetNum q)

theorem iteratedQGenocchiDetNum_def (q : K) :
    iteratedQGenocchiDetNum q = iteratedQAppellNum q (qGenocchiDetNum q) (qGenocchiDetNum q) := rfl

@[simp, grind =] theorem iteratedQGenocchiDetPoly_zero (q : K) :
    iteratedQGenocchiDetPoly q 0 = 1 := by simp [iteratedQGenocchiDetPoly_def]

@[simp, grind =] theorem iteratedQGenocchiDetNum_zero (q : K) :
    iteratedQGenocchiDetNum q 0 = 1 := by simp [iteratedQGenocchiDetNum_def]

@[simp, grind =] theorem eval_zero_iteratedQGenocchiDetPoly (q : K) (n : ℕ) :
    (iteratedQGenocchiDetPoly q n).eval 0 = iteratedQGenocchiDetNum q n := by
  simp [iteratedQGenocchiDetPoly_def, iteratedQGenocchiDetNum_def]

/-- Series expansion of the normalized determinant 2-iterated $q$-Genocchi polynomials. -/
theorem iteratedQGenocchiDetPoly_eq_sum (q : K) (n : ℕ) :
    iteratedQGenocchiDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiDetNum q k) * qGenocchiDetPoly q (n - k) := by
  rw [iteratedQGenocchiDetPoly_def, iteratedQAppellSeq_def, ← qGenocchiDetPoly_def]

/-- Series expansion of the normalized determinant 2-iterated $q$-Genocchi numbers. -/
theorem iteratedQGenocchiDetNum_eq_sum (q : K) (n : ℕ) :
    iteratedQGenocchiDetNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiDetNum q k * qGenocchiDetNum q (n - k) := by
  rw [iteratedQGenocchiDetNum_def, iteratedQAppellNum_eq_sum]

/-- The normalized determinant 2-iterated $q$-Genocchi polynomials form a $q$-Appell sequence. -/
theorem isQAppell_iteratedQGenocchiDetPoly (q : K) : IsQAppell q (iteratedQGenocchiDetPoly q) := by
  rw [iteratedQGenocchiDetPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qGenocchiDetNum_zero q)

/-- Every normalized determinant 2-iterated $q$-Genocchi polynomial is monic. -/
theorem monic_iteratedQGenocchiDetPoly (q : K) (n : ℕ) : (iteratedQGenocchiDetPoly q n).Monic := by
  rw [iteratedQGenocchiDetPoly_def]
  exact monic_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qGenocchiDetNum_zero q) n

/-- Every normalized determinant 2-iterated $q$-Genocchi polynomial of index `n` has exact natural
degree `n`. -/
theorem natDegree_iteratedQGenocchiDetPoly (q : K) (n : ℕ) :
    (iteratedQGenocchiDetPoly q n).natDegree = n := by
  rw [iteratedQGenocchiDetPoly_def]
  exact natDegree_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qGenocchiDetNum_zero q) n

/-! ### Mixed-type $q$-Appell polynomials, numbers, and commutativity -/

/-- The $q$-Bernoulli–Euler polynomials
${}_B E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} B_{n - k, q}(x)$ over a field `K`. -/
noncomputable def qBernoulliEulerPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qEulerNum q) (qBernoulliNum q)

theorem qBernoulliEulerPoly_def (q : K) :
    qBernoulliEulerPoly q = iteratedQAppellSeq q (qEulerNum q) (qBernoulliNum q) := rfl

/-- The $q$-Euler–Bernoulli polynomials
${}_E B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} E_{n - k, q}(x)$ over a field `K`. -/
noncomputable def qEulerBernoulliPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qBernoulliNum q) (qEulerNum q)

theorem qEulerBernoulliPoly_def (q : K) :
    qEulerBernoulliPoly q = iteratedQAppellSeq q (qBernoulliNum q) (qEulerNum q) := rfl

/-- The $q$-Bernoulli–Euler numbers ${}_B E_{n, q} := {}_B E_{n, q}(0)$ over a field `K`. -/
noncomputable def qBernoulliEulerNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qEulerNum q) (qBernoulliNum q)

theorem qBernoulliEulerNum_def (q : K) :
    qBernoulliEulerNum q = iteratedQAppellNum q (qEulerNum q) (qBernoulliNum q) := rfl

/-- The $q$-Euler–Bernoulli numbers ${}_E B_{n, q} := {}_E B_{n, q}(0)$ over a field `K`. -/
noncomputable def qEulerBernoulliNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qBernoulliNum q) (qEulerNum q)

theorem qEulerBernoulliNum_def (q : K) :
    qEulerBernoulliNum q = iteratedQAppellNum q (qBernoulliNum q) (qEulerNum q) := rfl

@[simp, grind =] theorem qBernoulliEulerPoly_zero (q : K) : qBernoulliEulerPoly q 0 = 1 := by
  simp [qBernoulliEulerPoly_def]

@[simp, grind =] theorem qEulerBernoulliPoly_zero (q : K) : qEulerBernoulliPoly q 0 = 1 := by
  simp [qEulerBernoulliPoly_def]

@[simp, grind =] theorem qBernoulliEulerNum_zero (q : K) : qBernoulliEulerNum q 0 = 1 := by
  simp [qBernoulliEulerNum_def]

@[simp, grind =] theorem qEulerBernoulliNum_zero (q : K) : qEulerBernoulliNum q 0 = 1 := by
  simp [qEulerBernoulliNum_def]

@[simp, grind =] theorem eval_zero_qBernoulliEulerPoly (q : K) (n : ℕ) :
    (qBernoulliEulerPoly q n).eval 0 = qBernoulliEulerNum q n := by
  simp [qBernoulliEulerPoly_def, qBernoulliEulerNum_def]

@[simp, grind =] theorem eval_zero_qEulerBernoulliPoly (q : K) (n : ℕ) :
    (qEulerBernoulliPoly q n).eval 0 = qEulerBernoulliNum q n := by
  simp [qEulerBernoulliPoly_def, qEulerBernoulliNum_def]

/-- Series expansion ${}_B E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} B_{n - k, q}(x)$ of
the $q$-Bernoulli–Euler polynomials. -/
theorem qBernoulliEulerPoly_eq_sum (q : K) (n : ℕ) :
    qBernoulliEulerPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qEulerNum q k) * qBernoulliPoly q (n - k) := by
  rw [qBernoulliEulerPoly_def, iteratedQAppellSeq_def, ← qBernoulliPoly_def]

/-- Series expansion ${}_E B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} E_{n - k, q}(x)$ of
the $q$-Euler–Bernoulli polynomials. -/
theorem qEulerBernoulliPoly_eq_sum (q : K) (n : ℕ) :
    qEulerBernoulliPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qBernoulliNum q k) * qEulerPoly q (n - k) := by
  rw [qEulerBernoulliPoly_def, iteratedQAppellSeq_def, ← qEulerPoly_def]

/-- Series expansion ${}_B E_{n, q} = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} B_{n - k, q}$ of the
$q$-Bernoulli–Euler numbers. -/
theorem qBernoulliEulerNum_eq_sum (q : K) (n : ℕ) :
    qBernoulliEulerNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qEulerNum q k * qBernoulliNum q (n - k) := by
  rw [qBernoulliEulerNum_def, iteratedQAppellNum_eq_sum]

/-- Series expansion ${}_E B_{n, q} = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} E_{n - k, q}$ of the
$q$-Euler–Bernoulli numbers. -/
theorem qEulerBernoulliNum_eq_sum (q : K) (n : ℕ) :
    qEulerBernoulliNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qBernoulliNum q k * qEulerNum q (n - k) := by
  rw [qEulerBernoulliNum_def, iteratedQAppellNum_eq_sum]

/-- Commutativity ${}_B E_{n, q}(x) = {}_E B_{n, q}(x)$ between the $q$-Bernoulli–Euler and
$q$-Euler–Bernoulli polynomials. -/
theorem qBernoulliEulerPoly_eq_qEulerBernoulliPoly (q : K) (n : ℕ) :
    qBernoulliEulerPoly q n = qEulerBernoulliPoly q n := by
  rw [qBernoulliEulerPoly_def, qEulerBernoulliPoly_def, iteratedQAppellSeq_comm]

/-- Commutativity ${}_B E_{n, q} = {}_E B_{n, q}$ between the $q$-Bernoulli–Euler and
$q$-Euler–Bernoulli numbers. -/
theorem qBernoulliEulerNum_eq_qEulerBernoulliNum (q : K) (n : ℕ) :
    qBernoulliEulerNum q n = qEulerBernoulliNum q n := by
  rw [qBernoulliEulerNum_def, qEulerBernoulliNum_def, iteratedQAppellNum_comm]

/-- The $q$-Bernoulli–Euler polynomials form a $q$-Appell sequence. -/
theorem isQAppell_qBernoulliEulerPoly (q : K) : IsQAppell q (qBernoulliEulerPoly q) := by
  rw [qBernoulliEulerPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qEulerNum_zero q) (qBernoulliNum_zero q)

/-- Every $q$-Bernoulli–Euler polynomial ${}_B E_{n, q}(x)$ is monic. -/
theorem monic_qBernoulliEulerPoly (q : K) (n : ℕ) : (qBernoulliEulerPoly q n).Monic := by
  rw [qBernoulliEulerPoly_def]
  exact monic_iteratedQAppellSeq q (qEulerNum_zero q) (qBernoulliNum_zero q) n

/-- Every $q$-Bernoulli–Euler polynomial ${}_B E_{n, q}(x)$ has exact natural degree `n`. -/
theorem natDegree_qBernoulliEulerPoly (q : K) (n : ℕ) :
    (qBernoulliEulerPoly q n).natDegree = n := by
  rw [qBernoulliEulerPoly_def]
  exact natDegree_iteratedQAppellSeq q (qEulerNum_zero q) (qBernoulliNum_zero q) n

/-- The generating-function $q$-Bernoulli–Genocchi polynomials
${}_B G_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} B_{n - k, q}(x)$ associated to
`qGenocchiEgfNum`. -/
noncomputable def qBernoulliGenocchiEgfPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiEgfNum q) (qBernoulliNum q)

theorem qBernoulliGenocchiEgfPoly_def (q : K) :
    qBernoulliGenocchiEgfPoly q = iteratedQAppellSeq q (qGenocchiEgfNum q) (qBernoulliNum q) := rfl

/-- The generating-function $q$-Genocchi–Bernoulli polynomials
${}_G B_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q B_{k, q} G_{n - k, q}(x)$ associated to
`qGenocchiEgfNum`. -/
noncomputable def qGenocchiBernoulliEgfPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qBernoulliNum q) (qGenocchiEgfNum q)

theorem qGenocchiBernoulliEgfPoly_def (q : K) :
    qGenocchiBernoulliEgfPoly q = iteratedQAppellSeq q (qBernoulliNum q) (qGenocchiEgfNum q) := rfl

/-- The generating-function $q$-Bernoulli–Genocchi numbers ${}_B G_{n, q} := {}_B G_{n, q}(0)$
associated to `qGenocchiEgfNum`. -/
noncomputable def qBernoulliGenocchiEgfNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiEgfNum q) (qBernoulliNum q)

theorem qBernoulliGenocchiEgfNum_def (q : K) :
    qBernoulliGenocchiEgfNum q = iteratedQAppellNum q (qGenocchiEgfNum q) (qBernoulliNum q) := rfl

/-- The generating-function $q$-Genocchi–Bernoulli numbers ${}_G B_{n, q} := {}_G B_{n, q}(0)$
associated to `qGenocchiEgfNum`. -/
noncomputable def qGenocchiBernoulliEgfNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qBernoulliNum q) (qGenocchiEgfNum q)

theorem qGenocchiBernoulliEgfNum_def (q : K) :
    qGenocchiBernoulliEgfNum q = iteratedQAppellNum q (qBernoulliNum q) (qGenocchiEgfNum q) := rfl

@[simp, grind =] theorem qBernoulliGenocchiEgfPoly_zero (q : K) :
    qBernoulliGenocchiEgfPoly q 0 = 0 := by simp [qBernoulliGenocchiEgfPoly_def]

@[simp, grind =] theorem qGenocchiBernoulliEgfPoly_zero (q : K) :
    qGenocchiBernoulliEgfPoly q 0 = 0 := by simp [qGenocchiBernoulliEgfPoly_def]

@[simp, grind =] theorem qBernoulliGenocchiEgfNum_zero (q : K) :
    qBernoulliGenocchiEgfNum q 0 = 0 := by simp [qBernoulliGenocchiEgfNum_def]

@[simp, grind =] theorem qGenocchiBernoulliEgfNum_zero (q : K) :
    qGenocchiBernoulliEgfNum q 0 = 0 := by simp [qGenocchiBernoulliEgfNum_def]

@[simp, grind =] theorem eval_zero_qBernoulliGenocchiEgfPoly (q : K) (n : ℕ) :
    (qBernoulliGenocchiEgfPoly q n).eval 0 = qBernoulliGenocchiEgfNum q n := by
  simp [qBernoulliGenocchiEgfPoly_def, qBernoulliGenocchiEgfNum_def]

@[simp, grind =] theorem eval_zero_qGenocchiBernoulliEgfPoly (q : K) (n : ℕ) :
    (qGenocchiBernoulliEgfPoly q n).eval 0 = qGenocchiBernoulliEgfNum q n := by
  simp [qGenocchiBernoulliEgfPoly_def, qGenocchiBernoulliEgfNum_def]

/-- Series expansion of the generating-function $q$-Bernoulli–Genocchi polynomials. -/
theorem qBernoulliGenocchiEgfPoly_eq_sum (q : K) (n : ℕ) :
    qBernoulliGenocchiEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiEgfNum q k) * qBernoulliPoly q (n - k) := by
  rw [qBernoulliGenocchiEgfPoly_def, iteratedQAppellSeq_def, ← qBernoulliPoly_def]

/-- Series expansion of the generating-function $q$-Genocchi–Bernoulli polynomials. -/
theorem qGenocchiBernoulliEgfPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiBernoulliEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qBernoulliNum q k) * qGenocchiEgfPoly q (n - k) := by
  rw [qGenocchiBernoulliEgfPoly_def, iteratedQAppellSeq_def, ← qGenocchiEgfPoly_def]

/-- Series expansion of the generating-function $q$-Bernoulli–Genocchi numbers. -/
theorem qBernoulliGenocchiEgfNum_eq_sum (q : K) (n : ℕ) :
    qBernoulliGenocchiEgfNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiEgfNum q k * qBernoulliNum q (n - k) := by
  rw [qBernoulliGenocchiEgfNum_def, iteratedQAppellNum_eq_sum]

/-- Series expansion of the generating-function $q$-Genocchi–Bernoulli numbers. -/
theorem qGenocchiBernoulliEgfNum_eq_sum (q : K) (n : ℕ) :
    qGenocchiBernoulliEgfNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qBernoulliNum q k * qGenocchiEgfNum q (n - k) := by
  rw [qGenocchiBernoulliEgfNum_def, iteratedQAppellNum_eq_sum]

/-- Commutativity ${}_B G_{n, q}(x) = {}_G B_{n, q}(x)$ for the generating-function
$q$-Bernoulli–Genocchi and $q$-Genocchi–Bernoulli polynomials. -/
theorem qBernoulliGenocchiEgfPoly_eq_qGenocchiBernoulliEgfPoly (q : K) (n : ℕ) :
    qBernoulliGenocchiEgfPoly q n = qGenocchiBernoulliEgfPoly q n := by
  rw [qBernoulliGenocchiEgfPoly_def, qGenocchiBernoulliEgfPoly_def, iteratedQAppellSeq_comm]

/-- Commutativity ${}_B G_{n, q} = {}_G B_{n, q}$ for the generating-function
$q$-Bernoulli–Genocchi and $q$-Genocchi–Bernoulli numbers. -/
theorem qBernoulliGenocchiEgfNum_eq_qGenocchiBernoulliEgfNum (q : K) (n : ℕ) :
    qBernoulliGenocchiEgfNum q n = qGenocchiBernoulliEgfNum q n := by
  rw [qBernoulliGenocchiEgfNum_def, qGenocchiBernoulliEgfNum_def, iteratedQAppellNum_comm]

/-- The normalized determinant $q$-Bernoulli–Genocchi polynomials associated to `qGenocchiDetNum`.
-/
noncomputable def qBernoulliGenocchiDetPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiDetNum q) (qBernoulliNum q)

theorem qBernoulliGenocchiDetPoly_def (q : K) :
    qBernoulliGenocchiDetPoly q = iteratedQAppellSeq q (qGenocchiDetNum q) (qBernoulliNum q) := rfl

/-- The normalized determinant $q$-Genocchi–Bernoulli polynomials associated to `qGenocchiDetNum`.
-/
noncomputable def qGenocchiBernoulliDetPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qBernoulliNum q) (qGenocchiDetNum q)

theorem qGenocchiBernoulliDetPoly_def (q : K) :
    qGenocchiBernoulliDetPoly q = iteratedQAppellSeq q (qBernoulliNum q) (qGenocchiDetNum q) := rfl

/-- The normalized determinant $q$-Bernoulli–Genocchi numbers associated to `qGenocchiDetNum`. -/
noncomputable def qBernoulliGenocchiDetNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiDetNum q) (qBernoulliNum q)

theorem qBernoulliGenocchiDetNum_def (q : K) :
    qBernoulliGenocchiDetNum q = iteratedQAppellNum q (qGenocchiDetNum q) (qBernoulliNum q) := rfl

/-- The normalized determinant $q$-Genocchi–Bernoulli numbers associated to `qGenocchiDetNum`. -/
noncomputable def qGenocchiBernoulliDetNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qBernoulliNum q) (qGenocchiDetNum q)

theorem qGenocchiBernoulliDetNum_def (q : K) :
    qGenocchiBernoulliDetNum q = iteratedQAppellNum q (qBernoulliNum q) (qGenocchiDetNum q) := rfl

@[simp, grind =] theorem qBernoulliGenocchiDetPoly_zero (q : K) :
    qBernoulliGenocchiDetPoly q 0 = 1 := by simp [qBernoulliGenocchiDetPoly_def]

@[simp, grind =] theorem qGenocchiBernoulliDetPoly_zero (q : K) :
    qGenocchiBernoulliDetPoly q 0 = 1 := by simp [qGenocchiBernoulliDetPoly_def]

@[simp, grind =] theorem qBernoulliGenocchiDetNum_zero (q : K) :
    qBernoulliGenocchiDetNum q 0 = 1 := by simp [qBernoulliGenocchiDetNum_def]

@[simp, grind =] theorem qGenocchiBernoulliDetNum_zero (q : K) :
    qGenocchiBernoulliDetNum q 0 = 1 := by simp [qGenocchiBernoulliDetNum_def]

@[simp, grind =] theorem eval_zero_qBernoulliGenocchiDetPoly (q : K) (n : ℕ) :
    (qBernoulliGenocchiDetPoly q n).eval 0 = qBernoulliGenocchiDetNum q n := by
  simp [qBernoulliGenocchiDetPoly_def, qBernoulliGenocchiDetNum_def]

@[simp, grind =] theorem eval_zero_qGenocchiBernoulliDetPoly (q : K) (n : ℕ) :
    (qGenocchiBernoulliDetPoly q n).eval 0 = qGenocchiBernoulliDetNum q n := by
  simp [qGenocchiBernoulliDetPoly_def, qGenocchiBernoulliDetNum_def]

/-- Series expansion of the normalized determinant $q$-Bernoulli–Genocchi polynomials. -/
theorem qBernoulliGenocchiDetPoly_eq_sum (q : K) (n : ℕ) :
    qBernoulliGenocchiDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiDetNum q k) * qBernoulliPoly q (n - k) := by
  rw [qBernoulliGenocchiDetPoly_def, iteratedQAppellSeq_def, ← qBernoulliPoly_def]

/-- Series expansion of the normalized determinant $q$-Genocchi–Bernoulli polynomials. -/
theorem qGenocchiBernoulliDetPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiBernoulliDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qBernoulliNum q k) * qGenocchiDetPoly q (n - k) := by
  rw [qGenocchiBernoulliDetPoly_def, iteratedQAppellSeq_def, ← qGenocchiDetPoly_def]

/-- Series expansion of the normalized determinant $q$-Bernoulli–Genocchi numbers. -/
theorem qBernoulliGenocchiDetNum_eq_sum (q : K) (n : ℕ) :
    qBernoulliGenocchiDetNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiDetNum q k * qBernoulliNum q (n - k) := by
  rw [qBernoulliGenocchiDetNum_def, iteratedQAppellNum_eq_sum]

/-- Series expansion of the normalized determinant $q$-Genocchi–Bernoulli numbers. -/
theorem qGenocchiBernoulliDetNum_eq_sum (q : K) (n : ℕ) :
    qGenocchiBernoulliDetNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qBernoulliNum q k * qGenocchiDetNum q (n - k) := by
  rw [qGenocchiBernoulliDetNum_def, iteratedQAppellNum_eq_sum]

/-- Commutativity ${}_B G_{n, q}(x) = {}_G B_{n, q}(x)$ for the normalized determinant
$q$-Bernoulli–Genocchi and $q$-Genocchi–Bernoulli polynomials. -/
theorem qBernoulliGenocchiDetPoly_eq_qGenocchiBernoulliDetPoly (q : K) (n : ℕ) :
    qBernoulliGenocchiDetPoly q n = qGenocchiBernoulliDetPoly q n := by
  rw [qBernoulliGenocchiDetPoly_def, qGenocchiBernoulliDetPoly_def, iteratedQAppellSeq_comm]

/-- Commutativity ${}_B G_{n, q} = {}_G B_{n, q}$ for the normalized determinant
$q$-Bernoulli–Genocchi and $q$-Genocchi–Bernoulli numbers. -/
theorem qBernoulliGenocchiDetNum_eq_qGenocchiBernoulliDetNum (q : K) (n : ℕ) :
    qBernoulliGenocchiDetNum q n = qGenocchiBernoulliDetNum q n := by
  rw [qBernoulliGenocchiDetNum_def, qGenocchiBernoulliDetNum_def, iteratedQAppellNum_comm]

/-- The normalized determinant $q$-Bernoulli–Genocchi polynomials form a $q$-Appell sequence. -/
theorem isQAppell_qBernoulliGenocchiDetPoly (q : K) :
    IsQAppell q (qBernoulliGenocchiDetPoly q) := by
  rw [qBernoulliGenocchiDetPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qBernoulliNum_zero q)

/-- Every normalized determinant $q$-Bernoulli–Genocchi polynomial is monic. -/
theorem monic_qBernoulliGenocchiDetPoly (q : K) (n : ℕ) :
    (qBernoulliGenocchiDetPoly q n).Monic := by
  rw [qBernoulliGenocchiDetPoly_def]
  exact monic_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qBernoulliNum_zero q) n

/-- Every normalized determinant $q$-Bernoulli–Genocchi polynomial of index `n` has exact natural
degree `n`. -/
theorem natDegree_qBernoulliGenocchiDetPoly (q : K) (n : ℕ) :
    (qBernoulliGenocchiDetPoly q n).natDegree = n := by
  rw [qBernoulliGenocchiDetPoly_def]
  exact natDegree_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qBernoulliNum_zero q) n

/-- The generating-function $q$-Euler–Genocchi polynomials
${}_E G_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q G_{k, q} E_{n - k, q}(x)$ associated to
`qGenocchiEgfNum`. -/
noncomputable def qEulerGenocchiEgfPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiEgfNum q) (qEulerNum q)

theorem qEulerGenocchiEgfPoly_def (q : K) :
    qEulerGenocchiEgfPoly q = iteratedQAppellSeq q (qGenocchiEgfNum q) (qEulerNum q) := rfl

/-- The generating-function $q$-Genocchi–Euler polynomials
${}_G E_{n, q}(x) = \sum_{k = 0}^n \binom{n}{k}_q E_{k, q} G_{n - k, q}(x)$ associated to
`qGenocchiEgfNum`. -/
noncomputable def qGenocchiEulerEgfPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qEulerNum q) (qGenocchiEgfNum q)

theorem qGenocchiEulerEgfPoly_def (q : K) :
    qGenocchiEulerEgfPoly q = iteratedQAppellSeq q (qEulerNum q) (qGenocchiEgfNum q) := rfl

/-- The generating-function $q$-Euler–Genocchi numbers ${}_E G_{n, q} := {}_E G_{n, q}(0)$
associated to `qGenocchiEgfNum`. -/
noncomputable def qEulerGenocchiEgfNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiEgfNum q) (qEulerNum q)

theorem qEulerGenocchiEgfNum_def (q : K) :
    qEulerGenocchiEgfNum q = iteratedQAppellNum q (qGenocchiEgfNum q) (qEulerNum q) := rfl

/-- The generating-function $q$-Genocchi–Euler numbers ${}_G E_{n, q} := {}_G E_{n, q}(0)$
associated to `qGenocchiEgfNum`. -/
noncomputable def qGenocchiEulerEgfNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qEulerNum q) (qGenocchiEgfNum q)

theorem qGenocchiEulerEgfNum_def (q : K) :
    qGenocchiEulerEgfNum q = iteratedQAppellNum q (qEulerNum q) (qGenocchiEgfNum q) := rfl

@[simp, grind =] theorem qEulerGenocchiEgfPoly_zero (q : K) : qEulerGenocchiEgfPoly q 0 = 0 := by
  simp [qEulerGenocchiEgfPoly_def]

@[simp, grind =] theorem qGenocchiEulerEgfPoly_zero (q : K) : qGenocchiEulerEgfPoly q 0 = 0 := by
  simp [qGenocchiEulerEgfPoly_def]

@[simp, grind =] theorem qEulerGenocchiEgfNum_zero (q : K) : qEulerGenocchiEgfNum q 0 = 0 := by
  simp [qEulerGenocchiEgfNum_def]

@[simp, grind =] theorem qGenocchiEulerEgfNum_zero (q : K) : qGenocchiEulerEgfNum q 0 = 0 := by
  simp [qGenocchiEulerEgfNum_def]

@[simp, grind =] theorem eval_zero_qEulerGenocchiEgfPoly (q : K) (n : ℕ) :
    (qEulerGenocchiEgfPoly q n).eval 0 = qEulerGenocchiEgfNum q n := by
  simp [qEulerGenocchiEgfPoly_def, qEulerGenocchiEgfNum_def]

@[simp, grind =] theorem eval_zero_qGenocchiEulerEgfPoly (q : K) (n : ℕ) :
    (qGenocchiEulerEgfPoly q n).eval 0 = qGenocchiEulerEgfNum q n := by
  simp [qGenocchiEulerEgfPoly_def, qGenocchiEulerEgfNum_def]

/-- Series expansion of the generating-function $q$-Euler–Genocchi polynomials. -/
theorem qEulerGenocchiEgfPoly_eq_sum (q : K) (n : ℕ) :
    qEulerGenocchiEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiEgfNum q k) * qEulerPoly q (n - k) := by
  rw [qEulerGenocchiEgfPoly_def, iteratedQAppellSeq_def, ← qEulerPoly_def]

/-- Series expansion of the generating-function $q$-Genocchi–Euler polynomials. -/
theorem qGenocchiEulerEgfPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiEulerEgfPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qEulerNum q k) * qGenocchiEgfPoly q (n - k) := by
  rw [qGenocchiEulerEgfPoly_def, iteratedQAppellSeq_def, ← qGenocchiEgfPoly_def]

/-- Series expansion of the generating-function $q$-Euler–Genocchi numbers. -/
theorem qEulerGenocchiEgfNum_eq_sum (q : K) (n : ℕ) :
    qEulerGenocchiEgfNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiEgfNum q k * qEulerNum q (n - k) := by
  rw [qEulerGenocchiEgfNum_def, iteratedQAppellNum_eq_sum]

/-- Series expansion of the generating-function $q$-Genocchi–Euler numbers. -/
theorem qGenocchiEulerEgfNum_eq_sum (q : K) (n : ℕ) :
    qGenocchiEulerEgfNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qEulerNum q k * qGenocchiEgfNum q (n - k) := by
  rw [qGenocchiEulerEgfNum_def, iteratedQAppellNum_eq_sum]

/-- Commutativity ${}_E G_{n, q}(x) = {}_G E_{n, q}(x)$ for the generating-function
$q$-Euler–Genocchi and $q$-Genocchi–Euler polynomials. -/
theorem qEulerGenocchiEgfPoly_eq_qGenocchiEulerEgfPoly (q : K) (n : ℕ) :
    qEulerGenocchiEgfPoly q n = qGenocchiEulerEgfPoly q n := by
  rw [qEulerGenocchiEgfPoly_def, qGenocchiEulerEgfPoly_def, iteratedQAppellSeq_comm]

/-- Commutativity ${}_E G_{n, q} = {}_G E_{n, q}$ for the generating-function $q$-Euler–Genocchi
and $q$-Genocchi–Euler numbers. -/
theorem qEulerGenocchiEgfNum_eq_qGenocchiEulerEgfNum (q : K) (n : ℕ) :
    qEulerGenocchiEgfNum q n = qGenocchiEulerEgfNum q n := by
  rw [qEulerGenocchiEgfNum_def, qGenocchiEulerEgfNum_def, iteratedQAppellNum_comm]

/-- The normalized determinant $q$-Euler–Genocchi polynomials associated to `qGenocchiDetNum`. -/
noncomputable def qEulerGenocchiDetPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qGenocchiDetNum q) (qEulerNum q)

theorem qEulerGenocchiDetPoly_def (q : K) :
    qEulerGenocchiDetPoly q = iteratedQAppellSeq q (qGenocchiDetNum q) (qEulerNum q) := rfl

/-- The normalized determinant $q$-Genocchi–Euler polynomials associated to `qGenocchiDetNum`. -/
noncomputable def qGenocchiEulerDetPoly (q : K) : ℕ → K[X] :=
  iteratedQAppellSeq q (qEulerNum q) (qGenocchiDetNum q)

theorem qGenocchiEulerDetPoly_def (q : K) :
    qGenocchiEulerDetPoly q = iteratedQAppellSeq q (qEulerNum q) (qGenocchiDetNum q) := rfl

/-- The normalized determinant $q$-Euler–Genocchi numbers associated to `qGenocchiDetNum`. -/
noncomputable def qEulerGenocchiDetNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qGenocchiDetNum q) (qEulerNum q)

theorem qEulerGenocchiDetNum_def (q : K) :
    qEulerGenocchiDetNum q = iteratedQAppellNum q (qGenocchiDetNum q) (qEulerNum q) := rfl

/-- The normalized determinant $q$-Genocchi–Euler numbers associated to `qGenocchiDetNum`. -/
noncomputable def qGenocchiEulerDetNum (q : K) : ℕ → K :=
  iteratedQAppellNum q (qEulerNum q) (qGenocchiDetNum q)

theorem qGenocchiEulerDetNum_def (q : K) :
    qGenocchiEulerDetNum q = iteratedQAppellNum q (qEulerNum q) (qGenocchiDetNum q) := rfl

@[simp, grind =] theorem qEulerGenocchiDetPoly_zero (q : K) : qEulerGenocchiDetPoly q 0 = 1 := by
  simp [qEulerGenocchiDetPoly_def]

@[simp, grind =] theorem qGenocchiEulerDetPoly_zero (q : K) : qGenocchiEulerDetPoly q 0 = 1 := by
  simp [qGenocchiEulerDetPoly_def]

@[simp, grind =] theorem qEulerGenocchiDetNum_zero (q : K) : qEulerGenocchiDetNum q 0 = 1 := by
  simp [qEulerGenocchiDetNum_def]

@[simp, grind =] theorem qGenocchiEulerDetNum_zero (q : K) : qGenocchiEulerDetNum q 0 = 1 := by
  simp [qGenocchiEulerDetNum_def]

@[simp, grind =] theorem eval_zero_qEulerGenocchiDetPoly (q : K) (n : ℕ) :
    (qEulerGenocchiDetPoly q n).eval 0 = qEulerGenocchiDetNum q n := by
  simp [qEulerGenocchiDetPoly_def, qEulerGenocchiDetNum_def]

@[simp, grind =] theorem eval_zero_qGenocchiEulerDetPoly (q : K) (n : ℕ) :
    (qGenocchiEulerDetPoly q n).eval 0 = qGenocchiEulerDetNum q n := by
  simp [qGenocchiEulerDetPoly_def, qGenocchiEulerDetNum_def]

/-- Series expansion of the normalized determinant $q$-Euler–Genocchi polynomials. -/
theorem qEulerGenocchiDetPoly_eq_sum (q : K) (n : ℕ) :
    qEulerGenocchiDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qGenocchiDetNum q k) * qEulerPoly q (n - k) := by
  rw [qEulerGenocchiDetPoly_def, iteratedQAppellSeq_def, ← qEulerPoly_def]

/-- Series expansion of the normalized determinant $q$-Genocchi–Euler polynomials. -/
theorem qGenocchiEulerDetPoly_eq_sum (q : K) (n : ℕ) :
    qGenocchiEulerDetPoly q n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * qEulerNum q k) * qGenocchiDetPoly q (n - k) := by
  rw [qGenocchiEulerDetPoly_def, iteratedQAppellSeq_def, ← qGenocchiDetPoly_def]

/-- Series expansion of the normalized determinant $q$-Euler–Genocchi numbers. -/
theorem qEulerGenocchiDetNum_eq_sum (q : K) (n : ℕ) :
    qEulerGenocchiDetNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qGenocchiDetNum q k * qEulerNum q (n - k) := by
  rw [qEulerGenocchiDetNum_def, iteratedQAppellNum_eq_sum]

/-- Series expansion of the normalized determinant $q$-Genocchi–Euler numbers. -/
theorem qGenocchiEulerDetNum_eq_sum (q : K) (n : ℕ) :
    qGenocchiEulerDetNum q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * qEulerNum q k * qGenocchiDetNum q (n - k) := by
  rw [qGenocchiEulerDetNum_def, iteratedQAppellNum_eq_sum]

/-- Commutativity ${}_E G_{n, q}(x) = {}_G E_{n, q}(x)$ for the normalized determinant
$q$-Euler–Genocchi and $q$-Genocchi–Euler polynomials. -/
theorem qEulerGenocchiDetPoly_eq_qGenocchiEulerDetPoly (q : K) (n : ℕ) :
    qEulerGenocchiDetPoly q n = qGenocchiEulerDetPoly q n := by
  rw [qEulerGenocchiDetPoly_def, qGenocchiEulerDetPoly_def, iteratedQAppellSeq_comm]

/-- Commutativity ${}_E G_{n, q} = {}_G E_{n, q}$ for the normalized determinant $q$-Euler–Genocchi
and $q$-Genocchi–Euler numbers. -/
theorem qEulerGenocchiDetNum_eq_qGenocchiEulerDetNum (q : K) (n : ℕ) :
    qEulerGenocchiDetNum q n = qGenocchiEulerDetNum q n := by
  rw [qEulerGenocchiDetNum_def, qGenocchiEulerDetNum_def, iteratedQAppellNum_comm]

/-- The normalized determinant $q$-Euler–Genocchi polynomials form a $q$-Appell sequence. -/
theorem isQAppell_qEulerGenocchiDetPoly (q : K) : IsQAppell q (qEulerGenocchiDetPoly q) := by
  rw [qEulerGenocchiDetPoly_def]
  exact isQAppell_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qEulerNum_zero q)

/-- Every normalized determinant $q$-Euler–Genocchi polynomial is monic. -/
theorem monic_qEulerGenocchiDetPoly (q : K) (n : ℕ) : (qEulerGenocchiDetPoly q n).Monic := by
  rw [qEulerGenocchiDetPoly_def]
  exact monic_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qEulerNum_zero q) n

/-- Every normalized determinant $q$-Euler–Genocchi polynomial of index `n` has exact natural degree
`n`. -/
theorem natDegree_qEulerGenocchiDetPoly (q : K) (n : ℕ) :
    (qEulerGenocchiDetPoly q n).natDegree = n := by
  rw [qEulerGenocchiDetPoly_def]
  exact natDegree_iteratedQAppellSeq q (qGenocchiDetNum_zero q) (qEulerNum_zero q) n

end SpecialFamilies

end Papers.arxiv_1606_04265
