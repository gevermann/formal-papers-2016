module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Collinear triples and
   quadruples in Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.05620 (v2),
   https://arxiv.org/abs/1610.05620. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_05620.Ingredients

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-!
# Collinear Triples and Quadruples in Planar Cartesian Products: Sharpness and Counterexamples

This module establishes prime-field counterexamples and sharpness witnesses for the unguarded
statements in Giorgis Petridis, *"Collinear triples and quadruples in Cartesian products in
$\mathbb{F}_p^2$"* (`arXiv:1610.05620v2`), under standard Lean axioms.

Every counterexample is constructed on the genuine affine-plane carriers `ZMod p` and
`AffineSubspace (ZMod p) (ZMod p × ZMod p)` satisfying all standing assumptions of the paper:
`p` is an odd prime (`[Fact p.Prime]` and `Odd p`), `A : Finset (ZMod p)` has cardinality at least
`2` (and arbitrarily large cardinality `N ≤ A.card` where applicable), and every line family
consists of genuine one-dimensional affine subspaces (`AffineSubspace.IsAffineLine`).

## Main declarations

- **Explicit prime-field subsets and point pencils**:
  `Papers.arxiv_1610_05620.initialFinset`,
  `Papers.arxiv_1610_05620.card_initialFinset`,
  `Papers.arxiv_1610_05620.pencilLines`,
  `Papers.arxiv_1610_05620.card_pencilLines`,
  `Papers.arxiv_1610_05620.card_pencilLines_le_pointLineIncidences`.
- **Diagonal-overcounting shift between collinear tuple counts and line-moment sums**:
  `Papers.arxiv_1610_05620.lineCubeSum_ne_collinearTripleCount_of_nonempty`,
  `Papers.arxiv_1610_05620.lineFourthSum_ne_collinearQuadrupleCount_of_nonempty`,
  `Papers.arxiv_1610_05620.lineIncidenceCount_univ`,
  `Papers.arxiv_1610_05620.lineCubeSum_univ`,
  `Papers.arxiv_1610_05620.collinearTripleCount_univ`,
  `Papers.arxiv_1610_05620.abs_collinearTripleCount_univ_sub_eq`,
  `Papers.arxiv_1610_05620.abs_collinearTripleCount_univ_sub_gt`,
  `Papers.arxiv_1610_05620.lineCubeSum_of_card_eq_two`,
  `Papers.arxiv_1610_05620.collinearTripleCount_of_card_eq_two`,
  `Papers.arxiv_1610_05620.lineFourthSum_of_card_eq_two`,
  `Papers.arxiv_1610_05620.collinearQuadrupleCount_of_card_eq_two`,
  `Papers.arxiv_1610_05620.not_exists_const_lineCubeSum_le_unguarded`,
  `Papers.arxiv_1610_05620.not_exists_const_lineFourthSum_le_unguarded`.
- **Counterexamples to unguarded Cartesian-product point–line incidence bounds**:
  `Papers.arxiv_1610_05620.exists_counterexample_sanity_check_two`,
  `Papers.arxiv_1610_05620.exists_arbitrarily_large_counterexample_sdz_unguarded`,
  `Papers.arxiv_1610_05620.not_exists_const_pointLineIncidences_sq_le_unguarded`.
- **Counterexamples to unguarded dyadic rich-line shell bounds when $M < 1$**:
  `Papers.arxiv_1610_05620.lineIncidenceCount_eq_one_of_mem_richLineShell_half`,
  `Papers.arxiv_1610_05620.sum_richLineShell_half_pow`,
  `Papers.arxiv_1610_05620.card_richLineShell_half_of_card_eq_two`,
  `Papers.arxiv_1610_05620.sub_sq_le_card_richLineShell_half`,
  `Papers.arxiv_1610_05620.exists_arbitrarily_large_counterexample_richLineShell_unguarded`,
  `Papers.arxiv_1610_05620.not_exists_const_card_richLineShell_le_unguarded`,
  `Papers.arxiv_1610_05620.not_exists_const_sum_richLineShell_cube_le_unguarded`,
  `Papers.arxiv_1610_05620.not_exists_const_sum_richLineShell_fourth_le_unguarded`.

## Source correspondence

Corresponds to the boundary regimes of `Col_Tri_v2.tex`:
- Section 1 (lines 96–101), Section 3 (Proposition 6, lines 264–283), and Section 4
  (lines 301–343): relationship between $T(A)$, $Q(A)$, $\sum_\ell i(\ell)^3$, and
  $\sum_\ell i(\ell)^4$.
- Section 2, Theorem 2 (lines 185–193) and Sanity Check (2) (line 192):
  Cartesian-product point–line incidences $\mathcal{I}(A \times A, L)$ when $|L| \ge |A|^3$ and
  $1$-rich lines are permitted.
- Section 2, Lemma 5 (lines 229–238): dyadic shell cardinality and moment bounds for
  $L_M = \{M < i(\ell) \le 2M\}$ when $2 |A|^{3/2} / p^{1/2} \le M < 1$.

## Formalization Notes

1. **Diagonal-overcounting shift (`Col_Tri_v2.tex`, lines 96–101, 264–269, 301–343)**:
   Because every single point $u \in A \times A$ lies on $p + 1$ lines of $\mathbb{F}_p^2$,
   $\sum_\ell i(\ell)^3 = T(A) + p |A|^2$ and $\sum_\ell i(\ell)^4 = Q(A) + p |A|^2$. Consequently:
   - On $A = \mathbb{F}_p$, $|T(\mathbb{F}_p) - (|\mathbb{F}_p|^6 / p + 2 |\mathbb{F}_p|^4)| =
     p^4 + p^3 > p |\mathbb{F}_p|^3$, exceeding the unadjusted Section 3 bound $p |A|^3$ while
     $\sum_\ell i(\ell)^3$ satisfies it (`abs_collinearTripleCount_univ_sub_gt`).
   - Conversely, when $|A| = 2$ and $p \to \infty$, $T(A) = 40$ and $Q(A) = 88$ remain bounded,
     whereas $\sum_\ell i(\ell)^3 = 4p + 40$ and $\sum_\ell i(\ell)^4 = 4p + 88$ grow linearly in
     $p$ and therefore cannot be bounded by $O(|A|^6 / p + p^{1/2} |A|^{7/2})$ or
     $O(|A|^8 / p^2 + \log(|A|) |A|^5)$ (`not_exists_const_lineCubeSum_le_unguarded`,
     `not_exists_const_lineFourthSum_le_unguarded`).
2. **Omission of $|L| < |A|^3$, $2$-richness, or $+ |L|$ in Theorem 2 and Sanity Check (2)
   (`Col_Tri_v2.tex`, lines 185–193)**:
   Taking $L$ to be the pencil of $p + 1$ lines through $(0, 0) \in A \times A$ yields
   $\mathcal{I}(A \times A, L) \ge p + 1$. For $p = 19$ and $|A| = 2$, $|L| = 20 \ge |A|^3$ and
   $|A||L| = 40 \le p^2$, while $|L|^{1/2} |A|^2 = 4 \sqrt{20} < 20 \le \mathcal{I}(A \times A, L)$
   (`exists_counterexample_sanity_check_two`). Allowing large odd primes $p$ and $|A| = \max(N, 2)$
   defeats $\mathcal{I}(A \times A, L) \le C |L|^{3/4} |A|^{5/4}$ for every constant $C$ and
   arbitrarily large sets $A$ (`exists_arbitrarily_large_counterexample_sdz_unguarded`).
3. **Omission of $1 \le M$ in Lemma 5 (`Col_Tri_v2.tex`, lines 229–238)**:
   When $M = 1/2$ and $p \ge 16 |A|^3$, the hypothesis $M \ge 2 |A|^{3/2} / p^{1/2}$ holds, yet
   $L_{1/2}$ consists of all $1$-rich tangent lines to $A \times A$ and has cardinality at least
   $p + 1 - |A|^2$, defeating all three bounds $|L_M| \le C |A|^5 / M^4$,
   $\sum_{\ell \in L_M} i(\ell)^3 \le C |A|^5 / M$, and $\sum_{\ell \in L_M} i(\ell)^4 \le C |A|^5$
   for every constant $C$ and arbitrarily large sets $A$
   (`exists_arbitrarily_large_counterexample_richLineShell_unguarded`).
-/

public section

namespace Papers.arxiv_1610_05620

open FiniteFieldIncidence (lineFinset)

/-! ### 1. Explicit Prime-Field Subsets and Point Pencils -/

section Helpers

/-- Explicit `N`-element subset `{0, 1, ..., N - 1}` mapped into `ZMod p` via `Nat.cast`. -/
def initialFinset (p N : ℕ) : Finset (ZMod p) :=
  (Finset.range N).image Nat.cast

/-- Definitional expansion of `initialFinset`. -/
theorem initialFinset_def (p N : ℕ) :
    initialFinset p N = (Finset.range N).image Nat.cast := by rfl

/-- Membership characterization for `initialFinset p N`. -/
@[simp, grind =]
theorem mem_initialFinset_iff {p N : ℕ} {x : ZMod p} :
    x ∈ initialFinset p N ↔ ∃ k < N, (k : ZMod p) = x := by
  simp [initialFinset]

/-- `initialFinset p 0` is empty. -/
@[simp]
theorem initialFinset_zero (p : ℕ) : initialFinset p 0 = ∅ := by
  simp [initialFinset]

/-- When `N ≤ p`, `initialFinset p N` has cardinality `N`. -/
@[simp]
theorem card_initialFinset {p N : ℕ} (hN : N ≤ p) :
    (initialFinset p N).card = N := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hN0 : N = 0 := Nat.eq_zero_of_le_zero hN
    subst hN0; simp
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [initialFinset_def, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hva : (a : ZMod p).val = a := ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hN)
    have hvb : (b : ZMod p).val = b := ZMod.val_natCast_of_lt (lt_of_lt_of_le hb hN)
    rw [← hva, ← hvb, hab]

/-- Whenever `1 ≤ N`, `0` belongs to `initialFinset p N`. -/
theorem zero_mem_initialFinset {p N : ℕ} (hN : 1 ≤ N) :
    (0 : ZMod p) ∈ initialFinset p N :=
  mem_initialFinset_iff.mpr ⟨0, hN, Nat.cast_zero⟩

/-- Whenever `2 ≤ N`, `1` belongs to `initialFinset p N`. -/
theorem one_mem_initialFinset {p N : ℕ} (hN : 2 ≤ N) :
    (1 : ZMod p) ∈ initialFinset p N :=
  mem_initialFinset_iff.mpr ⟨1, hN, Nat.cast_one⟩

/-- Whenever `1 ≤ N`, the origin `(0, 0)` belongs to `initialFinset p N ×ˢ initialFinset p N`. -/
theorem zero_zero_mem_product_initialFinset {p N : ℕ} (hN : 1 ≤ N) :
    ((0 : ZMod p), (0 : ZMod p)) ∈ initialFinset p N ×ˢ initialFinset p N :=
  Finset.mem_product.mpr ⟨zero_mem_initialFinset hN, zero_mem_initialFinset hN⟩

/-- The pencil of all `p + 1` affine lines in `ZMod p × ZMod p` passing through `u₀`. -/
noncomputable def pencilLines (p : ℕ) [Fact p.Prime] (u₀ : ZMod p × ZMod p) :
    Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) := by
  classical exact (allLines (ZMod p)).filter (u₀ ∈ ·)

/-- Definitional expansion of `pencilLines` under a decidable incidence predicate. -/
theorem pencilLines_def (p : ℕ) [Fact p.Prime] (u₀ : ZMod p × ZMod p)
    [DecidablePred fun ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p) ↦ u₀ ∈ ℓ] :
    pencilLines p u₀ = (allLines (ZMod p)).filter (u₀ ∈ ·) := by
  unfold pencilLines; ext ℓ; simp

/-- Membership characterization for `pencilLines p u₀`. -/
@[simp, grind =]
theorem mem_pencilLines_iff {p : ℕ} [Fact p.Prime] {u₀ : ZMod p × ZMod p}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} :
    ℓ ∈ pencilLines p u₀ ↔ ℓ.IsAffineLine ∧ u₀ ∈ ℓ := by
  classical rw [pencilLines_def, Finset.mem_filter, mem_allLines_iff]

/-- Every element of `pencilLines p u₀` is an affine line in `ZMod p × ZMod p`. -/
theorem isAffineLine_of_mem_pencilLines {p : ℕ} [Fact p.Prime] {u₀ : ZMod p × ZMod p}
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} (hℓ : ℓ ∈ pencilLines p u₀) :
    ℓ.IsAffineLine :=
  (mem_pencilLines_iff.mp hℓ).1

/-- The pencil of affine lines through any point `u₀ : ZMod p × ZMod p` has cardinality `p + 1`. -/
@[simp]
theorem card_pencilLines (p : ℕ) [Fact p.Prime] (u₀ : ZMod p × ZMod p) :
    (pencilLines p u₀).card = p + 1 := by
  classical rw [pencilLines_def, card_lines_through_point, ZMod.card]

/-- If `u₀ ∈ A ×ˢ A`, every line in `pencilLines p u₀` meets `A ×ˢ A` in at least one point. -/
theorem one_le_lineIncidenceCount_of_mem_pencilLines {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {u₀ : ZMod p × ZMod p} (hu₀ : u₀ ∈ A ×ˢ A)
    {ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p)} (hℓ : ℓ ∈ pencilLines p u₀) :
    1 ≤ lineIncidenceCount A ℓ := by
  classical
  rw [lineIncidenceCount_def]
  exact Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, (mem_pencilLines_iff.mp hℓ).2⟩⟩

/-- If `u₀ ∈ A ×ˢ A`, the point–line incidences between `A ×ˢ A` and `pencilLines p u₀` are at
least `p + 1`. -/
theorem card_pencilLines_le_pointLineIncidences {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {u₀ : ZMod p × ZMod p} (hu₀ : u₀ ∈ A ×ˢ A) :
    p + 1 ≤ AffineSubspace.pointLineIncidences (A ×ˢ A) (pencilLines p u₀) := by
  rw [pointLineIncidences_eq_sum_lineIncidenceCount]
  calc p + 1
      = ∑ _ℓ ∈ pencilLines p u₀, 1 := by
        rw [Finset.sum_const, card_pencilLines, smul_eq_mul, mul_one]
    _ ≤ ∑ ℓ ∈ pencilLines p u₀, lineIncidenceCount A ℓ :=
        Finset.sum_le_sum fun ℓ hℓ ↦ one_le_lineIncidenceCount_of_mem_pencilLines hu₀ hℓ

/-- For every natural threshold `B`, there exists an odd prime `p` strictly exceeding `B`. -/
private lemma cex_exists_odd_prime_gt (B : ℕ) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ B < p := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  have hgtB : B < p := lt_of_le_of_lt (le_max_left B 2) (Nat.lt_of_succ_le hle)
  have hgt2 : 2 < p := lt_of_le_of_lt (le_max_right B 2) (Nat.lt_of_succ_le hle)
  exact ⟨p, hp, hp.odd_of_ne_two (Nat.ne_of_gt hgt2), hgtB⟩

end Helpers

/-! ### 2. Diagonal-Overcounting Shift Between Collinear Tuple Counts and Line Moments -/

section DiagonalOvercountingShift

/-- Over any finite field `F`, `lineCubeSum A` is strictly larger than `collinearTripleCount A`
whenever `A` is nonempty, because each constant triple `(u, u, u)` lies on `|F| + 1` lines. -/
theorem lineCubeSum_ne_collinearTripleCount_of_nonempty {F : Type*} [Field F] [Fintype F]
    {A : Finset F} (hA : A.Nonempty) :
    lineCubeSum A ≠ collinearTripleCount A := by
  have hmul : 0 < Fintype.card F * A.card ^ 2 :=
    mul_pos Fintype.card_pos (pow_pos hA.card_pos 2)
  have hid := lineCubeSum_eq_collinearTripleCount_add A
  omega

/-- Over any finite field `F`, `lineFourthSum A` is strictly larger than
`collinearQuadrupleCount A` whenever `A` is nonempty, because each constant quadruple `(u, u, u, u)`
lies on `|F| + 1` lines. -/
theorem lineFourthSum_ne_collinearQuadrupleCount_of_nonempty {F : Type*} [Field F] [Fintype F]
    {A : Finset F} (hA : A.Nonempty) :
    lineFourthSum A ≠ collinearQuadrupleCount A := by
  have hmul : 0 < Fintype.card F * A.card ^ 2 :=
    mul_pos Fintype.card_pos (pow_pos hA.card_pos 2)
  have hid := lineFourthSum_eq_collinearQuadrupleCount_add A
  omega

/-- Every affine line in a finite affine plane `F × F` contains `|F|` points of
`Finset.univ ×ˢ Finset.univ`. -/
theorem lineIncidenceCount_univ {F : Type*} [Field F] [Fintype F]
    {ℓ : AffineSubspace F (F × F)} (hℓ : ℓ.IsAffineLine) :
    lineIncidenceCount (Finset.univ : Finset F) ℓ = Fintype.card F := by
  classical
  obtain ⟨ℓ₀, rfl⟩ := exists_toAffineSubspace_eq hℓ
  rw [lineIncidenceCount_toAffineSubspace]
  have huniv : ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F)) ∩ lineFinset ℓ₀ =
      lineFinset ℓ₀ := by ext p; simp
  rw [huniv, FiniteFieldIncidence.card_lineFinset]

/-- Over a finite field `F`, summing `i_F(ℓ) ^ 3` over all lines in `F × F` yields
`|F| ^ 5 + |F| ^ 4`. -/
theorem lineCubeSum_univ (F : Type*) [Field F] [Fintype F] :
    lineCubeSum (Finset.univ : Finset F) = Fintype.card F ^ 5 + Fintype.card F ^ 4 := by
  rw [lineCubeSum_def]
  calc ∑ ℓ ∈ allLines F, lineIncidenceCount (Finset.univ : Finset F) ℓ ^ 3
      = ∑ _ℓ ∈ allLines F, Fintype.card F ^ 3 :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [lineIncidenceCount_univ (mem_allLines_iff.mp hℓ)]
    _ = (Fintype.card F ^ 2 + Fintype.card F) * Fintype.card F ^ 3 := by
        rw [Finset.sum_const, card_allLines, smul_eq_mul]
    _ = Fintype.card F ^ 5 + Fintype.card F ^ 4 := by ring

/-- Over a finite field `F`, the number of ordered collinear triples in `F × F` equals
`|F| ^ 5 + |F| ^ 4 - |F| ^ 3`. -/
theorem collinearTripleCount_univ (F : Type*) [Field F] [Fintype F] :
    collinearTripleCount (Finset.univ : Finset F) + Fintype.card F ^ 3 =
      Fintype.card F ^ 5 + Fintype.card F ^ 4 := by
  have hid := lineCubeSum_eq_collinearTripleCount_add (Finset.univ : Finset F)
  rw [lineCubeSum_univ, Finset.card_univ,
    show Fintype.card F * Fintype.card F ^ 2 = Fintype.card F ^ 3 by ring] at hid
  exact hid.symm

/-- Exact third-moment deviation of `collinearTripleCount Finset.univ` over `ZMod p`: for every
prime `p`, `|T(ZMod p) - (|ZMod p| ^ 6 / p + 2 * |ZMod p| ^ 4)| = p ^ 4 + p ^ 3`. -/
theorem abs_collinearTripleCount_univ_sub_eq {p : ℕ} [Fact p.Prime] :
    |(collinearTripleCount (Finset.univ : Finset (ZMod p)) : ℝ) -
        (((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 6 / (p : ℝ) +
          2 * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 4)| =
      (p : ℝ) ^ 4 + (p : ℝ) ^ 3 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcard : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by simp [ZMod.card]
  have htrip :
      (collinearTripleCount (Finset.univ : Finset (ZMod p)) : ℝ) + (p : ℝ) ^ 3 =
        (p : ℝ) ^ 5 + (p : ℝ) ^ 4 := by
    exact_mod_cast (by simpa [ZMod.card] using collinearTripleCount_univ (ZMod p))
  have hdiff :
      (collinearTripleCount (Finset.univ : Finset (ZMod p)) : ℝ) -
          (((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 6 / (p : ℝ) +
            2 * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 4) =
        -((p : ℝ) ^ 4 + (p : ℝ) ^ 3) := by
    rw [hcard]
    have hdiv : (p : ℝ) ^ 6 / (p : ℝ) = (p : ℝ) ^ 5 := by field_simp [hp]
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]

/-- For every prime `p` (including every odd prime `p`), `collinearTripleCount Finset.univ`
strictly exceeds the unadjusted deviation bound `p * |A| ^ 3` that holds for `lineCubeSum`. -/
theorem abs_collinearTripleCount_univ_sub_gt {p : ℕ} [Fact p.Prime] :
    (p : ℝ) * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 3 <
      |(collinearTripleCount (Finset.univ : Finset (ZMod p)) : ℝ) -
          (((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 6 / (p : ℝ) +
            2 * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ 4)| := by
  rw [abs_collinearTripleCount_univ_sub_eq]
  have hcard : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by simp [ZMod.card]
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [hcard]
  linarith [pow_pos hp 3, show (p : ℝ) * (p : ℝ) ^ 3 = (p : ℝ) ^ 4 by ring]

/-- Pointwise polynomial identity for natural numbers `n ≤ 2`: `n ^ 3 = 3 * n ^ 2 - 2 * n`. -/
private lemma cex_cube_eq_of_le_two {n : ℕ} (hn : n ≤ 2) :
    n ^ 3 + 2 * n = 3 * n ^ 2 := by
  interval_cases n <;> rfl

/-- Pointwise polynomial identity for natural numbers `n ≤ 2`: `n ^ 4 + 6 * n = 7 * n ^ 2`. -/
private lemma cex_fourth_eq_of_le_two {n : ℕ} (hn : n ≤ 2) :
    n ^ 4 + 6 * n = 7 * n ^ 2 := by
  interval_cases n <;> rfl

/-- Exact third line-incidence moment of any `2`-element subset `A` of a finite field `F`:
`lineCubeSum A = 4 * |F| + 40`. -/
theorem lineCubeSum_of_card_eq_two {F : Type*} [Field F] [Fintype F] {A : Finset F}
    (hA : A.card = 2) :
    lineCubeSum A = 4 * Fintype.card F + 40 := by
  have h1 := sum_allLines_lineIncidenceCount A
  have h2 := sum_allLines_lineIncidenceCount_sq A
  have h3 : lineCubeSum A + 2 * ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ =
      3 * ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 2 := by
    rw [lineCubeSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ cex_cube_eq_of_le_two ?_
    exact (lineIncidenceCount_le_card A (mem_allLines_iff.mp hℓ)).trans_eq hA
  rw [hA] at h1 h2
  omega

/-- Exact collinear triple count of any `2`-element subset `A` of a finite field `F`:
`collinearTripleCount A = 40`, independent of the field size. -/
theorem collinearTripleCount_of_card_eq_two {F : Type*} [Field F] [Finite F] {A : Finset F}
    (hA : A.card = 2) :
    collinearTripleCount A = 40 := by
  have := Fintype.ofFinite F
  have hid := lineCubeSum_eq_collinearTripleCount_add A
  rw [lineCubeSum_of_card_eq_two hA, hA] at hid
  omega

/-- Exact fourth line-incidence moment of any `2`-element subset `A` of a finite field `F`:
`lineFourthSum A = 4 * |F| + 88`. -/
theorem lineFourthSum_of_card_eq_two {F : Type*} [Field F] [Fintype F] {A : Finset F}
    (hA : A.card = 2) :
    lineFourthSum A = 4 * Fintype.card F + 88 := by
  have h1 := sum_allLines_lineIncidenceCount A
  have h2 := sum_allLines_lineIncidenceCount_sq A
  have h4 : lineFourthSum A + 6 * ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ =
      7 * ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 2 := by
    rw [lineFourthSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ cex_fourth_eq_of_le_two ?_
    exact (lineIncidenceCount_le_card A (mem_allLines_iff.mp hℓ)).trans_eq hA
  rw [hA] at h1 h2
  omega

/-- Exact collinear quadruple count of any `2`-element subset `A` of a finite field `F`:
`collinearQuadrupleCount A = 88`, independent of the field size. -/
theorem collinearQuadrupleCount_of_card_eq_two {F : Type*} [Field F] [Finite F] {A : Finset F}
    (hA : A.card = 2) :
    collinearQuadrupleCount A = 88 := by
  have := Fintype.ofFinite F
  have hid := lineFourthSum_eq_collinearQuadrupleCount_add A
  rw [lineFourthSum_of_card_eq_two hA, hA] at hid
  omega

/-- No absolute constant `C` can bound `lineCubeSum A` by
`C * (|A| ^ 6 / p + p ^ (1 / 2) * |A| ^ (7 / 2))` uniformly over all odd primes `p` and subsets
`A ⊆ ZMod p` with `2 ≤ |A|`, because `lineCubeSum A` grows like `4 * p` when `|A| = 2`. -/
theorem not_exists_const_lineCubeSum_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card →
        (lineCubeSum A : ℝ) ≤
          C * ((A.card : ℝ) ^ 6 / (p : ℝ) +
            (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hCK : C ≤ K := le_max_left C 1
  obtain ⟨p, hp, hodd, hp_gt⟩ := cex_exists_odd_prime_gt (Nat.ceil ((20 * K) ^ 2) + 2)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := by omega
  let A : Finset (ZMod p) := initialFinset p 2
  have hAcard : A.card = 2 := card_initialFinset hp2
  have hbound := hC p hpFact hodd A (by omega)
  have hlow : 4 * (p : ℝ) ≤ (lineCubeSum A : ℝ) := by
    have hcube : lineCubeSum A = 4 * p + 40 := by
      simpa [ZMod.card] using lineCubeSum_of_card_eq_two hAcard
    have hnat : 4 * p ≤ lineCubeSum A := by omega
    exact_mod_cast hnat
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpR_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hrpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hpR_ge1 (by norm_num)
  have hdiv_le : (2 : ℝ) ^ 6 / (p : ℝ) ≤ 64 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) ^ 6 / (p : ℝ)
        ≤ (2 : ℝ) ^ 6 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos hpR_ge1
      _ = 64 * 1 := by norm_num
      _ ≤ 64 * (p : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_ge1 (by norm_num)
  have h2_rpow : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 := by
    calc (2 : ℝ) ^ (7 / 2 : ℝ)
        ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by norm_num
  have hrhs_le :
      C * ((A.card : ℝ) ^ 6 / (p : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (7 / 2 : ℝ)) ≤
        80 * K * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hAcard, Nat.cast_ofNat]
    have hinner_nonneg :
        0 ≤ (2 : ℝ) ^ 6 / (p : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (7 / 2 : ℝ) := by
      positivity
    calc C * ((2 : ℝ) ^ 6 / (p : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (7 / 2 : ℝ))
        ≤ K * ((2 : ℝ) ^ 6 / (p : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCK hinner_nonneg
      _ ≤ K * (64 * (p : ℝ) ^ (1 / 2 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) * 16) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hdiv_le ?_) hKpos.le
          exact mul_le_mul_of_nonneg_left h2_rpow (by positivity)
      _ = 80 * K * (p : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hp_le_rpow : (p : ℝ) ≤ 20 * K * (p : ℝ) ^ (1 / 2 : ℝ) := by
    linarith [hlow.trans (hbound.trans hrhs_le)]
  have hsq : (p : ℝ) ^ 2 ≤ (20 * K) ^ 2 * (p : ℝ) := by
    have hpow := pow_le_pow_left₀ hpR_pos.le hp_le_rpow 2
    have hp_half_sq : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hpR_pos.le]
    calc (p : ℝ) ^ 2
        ≤ (20 * K * (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := hpow
      _ = (20 * K) ^ 2 * ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = (20 * K) ^ 2 * (p : ℝ) := by rw [hp_half_sq]
  have hp_le_sq : (p : ℝ) ≤ (20 * K) ^ 2 := by
    nlinarith
  have hceil : (20 * K) ^ 2 ≤ (Nat.ceil ((20 * K) ^ 2) : ℝ) := Nat.le_ceil _
  have hp_gt_R : (Nat.ceil ((20 * K) ^ 2) : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hp_gt
  linarith

/-- No absolute constant `C` can bound `lineFourthSum A` by
`C * (|A| ^ 8 / p ^ 2 + log |A| * |A| ^ 5)` uniformly over all odd primes `p` and subsets
`A ⊆ ZMod p` with `2 ≤ |A|`, because `lineFourthSum A` grows like `4 * p` when `|A| = 2`. -/
theorem not_exists_const_lineFourthSum_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card →
        (lineFourthSum A : ℝ) ≤
          C * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 + Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) := by
  rintro ⟨C, hC⟩
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hCK : C ≤ K := le_max_left C 1
  let B : ℝ := K * (256 + 32 * Real.log 2)
  obtain ⟨p, hp, hodd, hp_gt⟩ := cex_exists_odd_prime_gt (Nat.ceil B + 2)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := by omega
  let A : Finset (ZMod p) := initialFinset p 2
  have hAcard : A.card = 2 := card_initialFinset hp2
  have hbound := hC p hpFact hodd A (by omega)
  have hlow : 4 * (p : ℝ) ≤ (lineFourthSum A : ℝ) := by
    have hfourth : lineFourthSum A = 4 * p + 88 := by
      simpa [ZMod.card] using lineFourthSum_of_card_eq_two hAcard
    have hnat : 4 * p ≤ lineFourthSum A := by omega
    exact_mod_cast hnat
  have hpR_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    nlinarith
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv_le : (2 : ℝ) ^ 8 / (p : ℝ) ^ 2 ≤ 256 := by
    calc (2 : ℝ) ^ 8 / (p : ℝ) ^ 2
        ≤ (2 : ℝ) ^ 8 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos hpR_ge1
      _ = 256 := by norm_num
  have hrhs_le :
      C * ((A.card : ℝ) ^ 8 / (p : ℝ) ^ 2 + Real.log (A.card : ℝ) * (A.card : ℝ) ^ 5) ≤ B := by
    rw [hAcard, Nat.cast_ofNat]
    calc C * ((2 : ℝ) ^ 8 / (p : ℝ) ^ 2 + Real.log 2 * (2 : ℝ) ^ 5)
        ≤ K * ((2 : ℝ) ^ 8 / (p : ℝ) ^ 2 + Real.log 2 * (2 : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hCK (by positivity)
      _ ≤ K * (256 + 32 * Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hKpos.le
          linarith
      _ = B := rfl
  have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have hp_gt_R : (Nat.ceil B : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hp_gt
  linarith [hlow.trans (hbound.trans hrhs_le)]

end DiagonalOvercountingShift

/-! ### 3. Counterexamples to Unguarded Cartesian-Product Incidence Bounds -/

section UnguardedIncidenceCounterexamples

/-- Explicit odd-prime counterexample (`p = 19`, `|A| = 2`, `|L| = 20`) showing that when `1`-rich
lines are permitted, the conditions `|A| ^ 3 ≤ |L|` and `|A| * |L| ≤ p ^ 2` do not imply the
unguarded Cauchy–Schwarz bound `I(A × A, L) ≤ |L| ^ (1 / 2) * |A| ^ 2`. -/
theorem exists_counterexample_sanity_check_two :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Finset (ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
      Odd p ∧ 2 ≤ A.card ∧ (∀ ℓ ∈ L, ℓ.IsAffineLine) ∧ A.card ^ 3 ≤ L.card ∧
        (A.card : ℝ) * (L.card : ℝ) ≤ (p : ℝ) ^ 2 ∧
        (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 <
          (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) := by
  have hpFact : Fact (Nat.Prime 19) := ⟨by decide⟩
  let A : Finset (ZMod 19) := initialFinset 19 2
  let L : Finset (AffineSubspace (ZMod 19) (ZMod 19 × ZMod 19)) := pencilLines 19 (0, 0)
  have hAcard : A.card = 2 := card_initialFinset (by decide : 2 ≤ 19)
  have hLcard : L.card = 20 := card_pencilLines 19 (0, 0)
  have hinc : 20 ≤ AffineSubspace.pointLineIncidences (A ×ˢ A) L :=
    card_pencilLines_le_pointLineIncidences (zero_zero_mem_product_initialFinset (by decide))
  refine ⟨19, hpFact, A, L, by decide, by omega,
    fun _ hℓ ↦ isAffineLine_of_mem_pencilLines hℓ, by rw [hAcard, hLcard]; decide, ?_, ?_⟩
  · rw [hAcard, hLcard]
    norm_num
  · rw [hAcard, hLcard, Nat.cast_ofNat, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt 20 < 5 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hincR : (20 : ℝ) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) := by
      exact_mod_cast hinc
    linarith

/-- For every size threshold `N` and constant `C`, there exist an odd prime `p`, a subset
`A ⊆ ZMod p` with `max N 2 ≤ |A|`, and a family `L` of affine lines in `ZMod p × ZMod p`
satisfying `|A| ^ 3 ≤ |L|` and `|A| * |L| ≤ p ^ 2` while violating
`I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4))`. -/
theorem exists_arbitrarily_large_counterexample_sdz_unguarded (N : ℕ) (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Finset (ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
      Odd p ∧ N ≤ A.card ∧ 2 ≤ A.card ∧ (∀ ℓ ∈ L, ℓ.IsAffineLine) ∧ A.card ^ 3 ≤ L.card ∧
        (A.card : ℝ) * (L.card : ℝ) ≤ (p : ℝ) ^ 2 ∧
        C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) <
          (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) := by
  let k : ℕ := max N 2
  have hkN : N ≤ k := le_max_left N 2
  have hk2 : 2 ≤ k := le_max_right N 2
  have h2k_le_k3 : 2 * k ≤ k ^ 3 := by
    calc 2 * k = k * 2 := mul_comm 2 k
      _ ≤ k * (k * k) := Nat.mul_le_mul_left k (by nlinarith)
      _ = k ^ 3 := by ring
  let K : ℝ := max C 1
  have hCK : C ≤ K := le_max_left C 1
  let R : ℝ := (K * (k : ℝ) ^ (5 / 4 : ℝ)) ^ 4
  obtain ⟨p, hp, hodd, hp_gt⟩ := cex_exists_odd_prime_gt (max (k ^ 3 + 3) (Nat.ceil R + 3))
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hk3_lt_p : k ^ 3 < p := by
    have hle : k ^ 3 + 3 ≤ max (k ^ 3 + 3) (Nat.ceil R + 3) := le_max_left _ _
    omega
  have hk_le_p : k ≤ p := (by omega : k ≤ 2 * k).trans (h2k_le_k3.trans hk3_lt_p.le)
  let A : Finset (ZMod p) := initialFinset p k
  let L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) := pencilLines p (0, 0)
  have hAcard : A.card = k := card_initialFinset hk_le_p
  have hLcard : L.card = p + 1 := card_pencilLines p (0, 0)
  have hinc : p + 1 ≤ AffineSubspace.pointLineIncidences (A ×ˢ A) L :=
    card_pencilLines_le_pointLineIncidences
      (zero_zero_mem_product_initialFinset (by omega : 1 ≤ k))
  refine ⟨p, hpFact, A, L, hodd, by omega, by omega,
    fun _ hℓ ↦ isAffineLine_of_mem_pencilLines hℓ, by rw [hAcard, hLcard]; omega, ?_, ?_⟩
  · have hnat : k * (p + 1) ≤ p ^ 2 := by
      calc k * (p + 1)
          ≤ k * (2 * p) := Nat.mul_le_mul_left k (by omega)
        _ = (2 * k) * p := by ring
        _ ≤ k ^ 3 * p := Nat.mul_le_mul_right p h2k_le_k3
        _ ≤ p * p := Nat.mul_le_mul_right p hk3_lt_p.le
        _ = p ^ 2 := (sq p).symm
    rw [hAcard, hLcard]
    exact_mod_cast hnat
  · set m : ℝ := ((p + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos p)
    have hm34 : (m ^ (3 / 4 : ℝ)) ^ 4 = m ^ 3 := by
      rw [← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm_pos.le,
        show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hR_lt_m : R < m := by
      have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have hlt_nat : Nat.ceil R + 3 < p :=
        lt_of_le_of_lt (le_max_right (k ^ 3 + 3) (Nat.ceil R + 3)) hp_gt
      have hlt_R : (Nat.ceil R : ℝ) + 3 < (p : ℝ) := by exact_mod_cast hlt_nat
      have hm_eq : m = (p : ℝ) + 1 := by simp [m]
      linarith
    have hpow4 : (K * (m ^ (3 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ))) ^ 4 < m ^ 4 := by
      calc (K * (m ^ (3 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ))) ^ 4
          = R * (m ^ (3 / 4 : ℝ)) ^ 4 := by ring
        _ = R * m ^ 3 := by rw [hm34]
        _ < m * m ^ 3 := mul_lt_mul_of_pos_right hR_lt_m (pow_pos hm_pos 3)
        _ = m ^ 4 := by ring
    have hK_lt_m : K * (m ^ (3 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ)) < m :=
      lt_of_pow_lt_pow_left₀ 4 hm_pos.le hpow4
    have hC_le_K :
        C * (m ^ (3 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ)) ≤
          K * (m ^ (3 / 4 : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hCK (by positivity)
    have hm_le_inc : m ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) := by
      dsimp only [m]
      exact_mod_cast hinc
    rw [hAcard, hLcard]
    exact (hC_le_K.trans_lt hK_lt_m).trans_le hm_le_inc

/-- No absolute constant `C` satisfies the unguarded Cartesian-square incidence bound
`I(A × A, L) ≤ C * (|L| ^ (3 / 4) * |A| ^ (5 / 4))` across all odd primes `p`, sets `A ⊆ ZMod p`
with `2 ≤ |A|`, and affine line families `L` with `|A| ^ 3 ≤ |L|` and `|A| * |L| ≤ p ^ 2`. -/
theorem not_exists_const_pointLineIncidences_sq_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ (A : Finset (ZMod p)) (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        2 ≤ A.card → (∀ ℓ ∈ L, ℓ.IsAffineLine) → A.card ^ 3 ≤ L.card →
          (A.card : ℝ) * (L.card : ℝ) ≤ (p : ℝ) ^ 2 →
            (AffineSubspace.pointLineIncidences (A ×ˢ A) L : ℝ) ≤
              C * ((L.card : ℝ) ^ (3 / 4 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ)) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpFact, A, L, hodd, _, hA2, hL, hA3, hAL, hlt⟩ :=
    exists_arbitrarily_large_counterexample_sdz_unguarded 2 C
  exact not_le_of_gt hlt (hC p hpFact hodd A L hA2 hL hA3 hAL)

end UnguardedIncidenceCounterexamples

/-! ### 4. Counterexamples to Unguarded Dyadic Rich-Line Shell Bounds When $M < 1$ -/

section UnguardedRichLineShellCounterexamples

/-- Every line in the dyadic shell `richLineShell A (1 / 2)` meets `A ×ˢ A` in exactly `1` point. -/
theorem lineIncidenceCount_eq_one_of_mem_richLineShell_half {F : Type*} [Field F] [Fintype F]
    {A : Finset F} {ℓ : AffineSubspace F (F × F)} (hℓ : ℓ ∈ richLineShell A (1 / 2)) :
    lineIncidenceCount A ℓ = 1 := by
  obtain ⟨_, hgt, hle⟩ := mem_richLineShell_iff.mp hℓ
  have hposR : (0 : ℝ) < (lineIncidenceCount A ℓ : ℝ) := by linarith
  have hle1R : (lineIncidenceCount A ℓ : ℝ) ≤ (1 : ℕ) := by
    norm_num at hle ⊢
    exact hle
  have hpos : 0 < lineIncidenceCount A ℓ := Nat.cast_pos.mp hposR
  have hle1 : lineIncidenceCount A ℓ ≤ 1 := Nat.cast_le.mp hle1R
  omega

/-- Membership in `richLineShell A (1 / 2)` holds if and only if `ℓ` is an affine line meeting
`A ×ˢ A` in exactly `1` point. -/
theorem mem_richLineShell_half_iff {F : Type*} [Field F] [Fintype F] {A : Finset F}
    {ℓ : AffineSubspace F (F × F)} :
    ℓ ∈ richLineShell A (1 / 2) ↔ ℓ.IsAffineLine ∧ lineIncidenceCount A ℓ = 1 := by
  refine ⟨fun hℓ ↦ ⟨isAffineLine_of_mem_richLineShell hℓ,
    lineIncidenceCount_eq_one_of_mem_richLineShell_half hℓ⟩, ?_⟩
  rintro ⟨hℓ, h1⟩
  rw [mem_richLineShell_iff, h1]
  exact ⟨hℓ, by norm_num, by norm_num⟩

/-- Every `k`-th incidence moment over `richLineShell A (1 / 2)` equals the cardinality of
`richLineShell A (1 / 2)`. -/
theorem sum_richLineShell_half_pow {F : Type*} [Field F] [Fintype F] (A : Finset F) (k : ℕ) :
    ∑ ℓ ∈ richLineShell A (1 / 2), (lineIncidenceCount A ℓ : ℝ) ^ k =
      ((richLineShell A (1 / 2)).card : ℝ) := by
  calc ∑ ℓ ∈ richLineShell A (1 / 2), (lineIncidenceCount A ℓ : ℝ) ^ k
      = ∑ _ℓ ∈ richLineShell A (1 / 2), (1 : ℝ) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          rw [lineIncidenceCount_eq_one_of_mem_richLineShell_half hℓ, Nat.cast_one, one_pow]
    _ = ((richLineShell A (1 / 2)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Pointwise quadratic indicator for `n = 1` among natural numbers `n ≤ 2`:
`n ^ 2 + (if n = 1 then 1 else 0) = 2 * n`. -/
private lemma cex_indicator_one_of_le_two {n : ℕ} (hn : n ≤ 2) :
    n ^ 2 + (if n = 1 then 1 else 0) = 2 * n := by
  interval_cases n <;> rfl

/-- For any `2`-element subset `A` of a finite field `F`, the `1`-rich shell
`richLineShell A (1 / 2)` contains exactly `4 * |F| - 8` tangent lines. -/
theorem card_richLineShell_half_of_card_eq_two {F : Type*} [Field F] [Fintype F] {A : Finset F}
    (hA : A.card = 2) :
    (richLineShell A (1 / 2)).card = 4 * Fintype.card F - 8 := by
  classical
  have hfilt :
      richLineShell A (1 / 2) = (allLines F).filter (fun ℓ ↦ lineIncidenceCount A ℓ = 1) := by
    ext ℓ
    rw [mem_richLineShell_half_iff, Finset.mem_filter, mem_allLines_iff]
  have h1 := sum_allLines_lineIncidenceCount A
  have h2 := sum_allLines_lineIncidenceCount_sq A
  have hind :
      (∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ ^ 2) + (richLineShell A (1 / 2)).card =
        2 * ∑ ℓ ∈ allLines F, lineIncidenceCount A ℓ := by
    rw [hfilt, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ cex_indicator_one_of_le_two ?_
    exact (lineIncidenceCount_le_card A (mem_allLines_iff.mp hℓ)).trans_eq hA
  rw [hA] at h1 h2
  omega

/-- Over `ZMod p`, every nonempty subset `A` admits at least `p + 1 - |A| ^ 2` tangent lines in
`richLineShell A (1 / 2)` obtained from the pencil of `p + 1` lines through a point of `A ×ˢ A`. -/
theorem sub_sq_le_card_richLineShell_half {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    p + 1 - A.card ^ 2 ≤ (richLineShell A (1 / 2)).card := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  let u₀ : ZMod p × ZMod p := (a₀, a₀)
  have hu₀ : u₀ ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha₀, ha₀⟩
  let L₂ := (pencilLines p u₀).filter (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ)
  let L₁ := (pencilLines p u₀).filter (fun ℓ ↦ ¬ 2 ≤ lineIncidenceCount A ℓ)
  have hpart : L₂.card + L₁.card = p + 1 := by
    have hsum := Finset.sum_filter_add_sum_filter_not (pencilLines p u₀)
      (fun ℓ ↦ 2 ≤ lineIncidenceCount A ℓ) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_pencilLines] at hsum
    exact hsum
  have hL₂_sub : L₂ ⊆ ((A ×ˢ A).erase u₀).image (fun q ↦ line[ZMod p, u₀, q]) := by
    intro ℓ hℓ
    obtain ⟨hpen, h2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hLine, hu₀ℓ⟩ := mem_pencilLines_iff.mp hpen
    rw [lineIncidenceCount_def] at h2
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((A ×ˢ A).filter (· ∈ ℓ)).card)
    obtain ⟨hxA, hxℓ⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA, hyℓ⟩ := Finset.mem_filter.mp hy
    by_cases hxu : x = u₀
    · have hyu : y ≠ u₀ := fun h ↦ hxy (hxu.trans h.symm)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyu, hyA⟩,
        (hLine.eq_affineSpan_pair hyu.symm hu₀ℓ hyℓ).symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxu, hxA⟩,
        (hLine.eq_affineSpan_pair (Ne.symm hxu) hu₀ℓ hxℓ).symm⟩
  have hL₂_le : L₂.card ≤ A.card ^ 2 := by
    calc L₂.card
        ≤ (((A ×ˢ A).erase u₀).image (fun q ↦ line[ZMod p, u₀, q])).card :=
          Finset.card_le_card hL₂_sub
      _ ≤ ((A ×ˢ A).erase u₀).card := Finset.card_image_le
      _ ≤ (A ×ˢ A).card := Finset.card_erase_le
      _ = A.card ^ 2 := by rw [Finset.card_product, sq]
  have hL₁_sub : L₁ ⊆ richLineShell A (1 / 2) := by
    intro ℓ hℓ
    obtain ⟨hpen, hnot2⟩ := Finset.mem_filter.mp hℓ
    have hge1 := one_le_lineIncidenceCount_of_mem_pencilLines hu₀ hpen
    exact mem_richLineShell_half_iff.mpr ⟨isAffineLine_of_mem_pencilLines hpen, by omega⟩
  have hL₁_le : L₁.card ≤ (richLineShell A (1 / 2)).card := Finset.card_le_card hL₁_sub
  omega

/-- For every size threshold `N` and constant `C`, there exist an odd prime `p`, a subset
`A ⊆ ZMod p` with `max N 2 ≤ |A|`, and a positive parameter `M` (`M = 1 / 2`) satisfying
`2 * |A| ^ (3 / 2) / p ^ (1 / 2) ≤ M` while simultaneously violating all three dyadic shell bounds
`|L_M| ≤ C * (|A| ^ 5 / M ^ 4)`, `∑ ℓ ∈ L_M, i_A(ℓ) ^ 3 ≤ C * (|A| ^ 5 / M)`, and
`∑ ℓ ∈ L_M, i_A(ℓ) ^ 4 ≤ C * |A| ^ 5`. -/
theorem exists_arbitrarily_large_counterexample_richLineShell_unguarded (N : ℕ) (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A : Finset (ZMod p)) (M : ℝ),
      Odd p ∧ N ≤ A.card ∧ 2 ≤ A.card ∧ 0 < M ∧
        2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M ∧
        C * ((A.card : ℝ) ^ 5 / M ^ 4) < ((richLineShell A M).card : ℝ) ∧
        C * ((A.card : ℝ) ^ 5 / M) <
          (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 3) ∧
        C * (A.card : ℝ) ^ 5 <
          (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 4) := by
  let k : ℕ := max N 2
  have hkN : N ≤ k := le_max_left N 2
  have hk2 : 2 ≤ k := le_max_right N 2
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hCK : C ≤ K := le_max_left C 1
  let T : ℝ := K * (16 * (k : ℝ) ^ 5)
  let B : ℕ := max (16 * k ^ 3) (k ^ 2 + Nat.ceil T + 2)
  obtain ⟨p, hp, hodd, hp_gt⟩ := cex_exists_odd_prime_gt B
  have hpFact : Fact p.Prime := ⟨hp⟩
  have h16k3_lt_p : 16 * k ^ 3 < p :=
    lt_of_le_of_lt (le_max_left (16 * k ^ 3) (k ^ 2 + Nat.ceil T + 2)) hp_gt
  have hk2_ceil_lt_p : k ^ 2 + Nat.ceil T + 2 < p :=
    lt_of_le_of_lt (le_max_right (16 * k ^ 3) (k ^ 2 + Nat.ceil T + 2)) hp_gt
  have hk_le_k3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) k
  have hk_le_p : k ≤ p := by omega
  let A : Finset (ZMod p) := initialFinset p k
  have hAcard : A.card = k := card_initialFinset hk_le_p
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hM_low : 2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [hAcard, div_le_iff₀ (Real.rpow_pos_of_pos hpR_pos _)]
    have hk3_eq : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg k),
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hp_eq : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hpR_pos.le]
    have h16R : 16 * (k : ℝ) ^ 3 ≤ (p : ℝ) := by exact_mod_cast h16k3_lt_p.le
    have hsq : (4 * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, hk3_eq, hp_eq]; linarith
    linarith [le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq]
  have hshell_gt : T < ((richLineShell A (1 / 2)).card : ℝ) := by
    have hsub := sub_sq_le_card_richLineShell_half hAne
    rw [hAcard] at hsub
    have hle_nat : p + 1 ≤ k ^ 2 + (richLineShell A (1 / 2)).card := by omega
    have hle_R : (p : ℝ) + 1 ≤ (k : ℝ) ^ 2 + ((richLineShell A (1 / 2)).card : ℝ) := by
      exact_mod_cast hle_nat
    have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
    have hp_R : (k : ℝ) ^ 2 + (Nat.ceil T : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hk2_ceil_lt_p
    linarith
  have hk5_nn : (0 : ℝ) ≤ (k : ℝ) ^ 5 := by positivity
  refine ⟨p, hpFact, A, (1 / 2 : ℝ), hodd, by omega, by omega, by norm_num, hM_low, ?_, ?_, ?_⟩
  · rw [hAcard, show (k : ℝ) ^ 5 / (1 / 2 : ℝ) ^ 4 = 16 * (k : ℝ) ^ 5 by ring]
    exact (mul_le_mul_of_nonneg_right hCK (by positivity)).trans_lt hshell_gt
  · rw [sum_richLineShell_half_pow A 3, hAcard,
      show (k : ℝ) ^ 5 / (1 / 2 : ℝ) = 2 * (k : ℝ) ^ 5 by ring]
    have h2_le_16 : K * (2 * (k : ℝ) ^ 5) ≤ T := by dsimp only [T]; nlinarith
    exact ((mul_le_mul_of_nonneg_right hCK (by positivity)).trans h2_le_16).trans_lt hshell_gt
  · rw [sum_richLineShell_half_pow A 4, hAcard]
    have h1_le_16 : K * (k : ℝ) ^ 5 ≤ T := by dsimp only [T]; nlinarith
    exact ((mul_le_mul_of_nonneg_right hCK hk5_nn).trans h1_le_16).trans_lt hshell_gt

/-- No absolute constant `C` satisfies the unguarded rich-shell cardinality bound
`|richLineShell A M| ≤ C * (|A| ^ 5 / M ^ 4)` across all odd primes `p`, subsets `A ⊆ ZMod p` with
`2 ≤ |A|`, and parameters `M > 0` with `2 * |A| ^ (3 / 2) / p ^ (1 / 2) ≤ M`. -/
theorem not_exists_const_card_richLineShell_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ (A : Finset (ZMod p)) (M : ℝ), 2 ≤ A.card → 0 < M →
        2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M →
          ((richLineShell A M).card : ℝ) ≤ C * ((A.card : ℝ) ^ 5 / M ^ 4) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpFact, A, M, hodd, _, hA2, hM0, hM_low, hcard, _, _⟩ :=
    exists_arbitrarily_large_counterexample_richLineShell_unguarded 2 C
  exact not_le_of_gt hcard (hC p hpFact hodd A M hA2 hM0 hM_low)

/-- No absolute constant `C` satisfies the unguarded rich-shell third-moment bound
`∑ ℓ ∈ richLineShell A M, i_A(ℓ) ^ 3 ≤ C * (|A| ^ 5 / M)` across all odd primes `p`, subsets
`A ⊆ ZMod p` with `2 ≤ |A|`, and parameters `M > 0` with
`2 * |A| ^ (3 / 2) / p ^ (1 / 2) ≤ M`. -/
theorem not_exists_const_sum_richLineShell_cube_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ (A : Finset (ZMod p)) (M : ℝ), 2 ≤ A.card → 0 < M →
        2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M →
          (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 3) ≤
            C * ((A.card : ℝ) ^ 5 / M) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpFact, A, M, hodd, _, hA2, hM0, hM_low, _, hcube, _⟩ :=
    exists_arbitrarily_large_counterexample_richLineShell_unguarded 2 C
  exact not_le_of_gt hcube (hC p hpFact hodd A M hA2 hM0 hM_low)

/-- No absolute constant `C` satisfies the unguarded rich-shell fourth-moment bound
`∑ ℓ ∈ richLineShell A M, i_A(ℓ) ^ 4 ≤ C * |A| ^ 5` across all odd primes `p`, subsets
`A ⊆ ZMod p` with `2 ≤ |A|`, and parameters `M > 0` with
`2 * |A| ^ (3 / 2) / p ^ (1 / 2) ≤ M`. -/
theorem not_exists_const_sum_richLineShell_fourth_le_unguarded :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) (_ : Fact p.Prime), Odd p →
      ∀ (A : Finset (ZMod p)) (M : ℝ), 2 ≤ A.card → 0 < M →
        2 * (A.card : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ (1 / 2 : ℝ) ≤ M →
          (∑ ℓ ∈ richLineShell A M, (lineIncidenceCount A ℓ : ℝ) ^ 4) ≤
            C * (A.card : ℝ) ^ 5 := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpFact, A, M, hodd, _, hA2, hM0, hM_low, _, _, hfourth⟩ :=
    exists_arbitrarily_large_counterexample_richLineShell_unguarded 2 C
  exact not_le_of_gt hfourth (hC p hpFact hodd A M hA2 hM0 hM_low)

end UnguardedRichLineShellCounterexamples

end Papers.arxiv_1610_05620
