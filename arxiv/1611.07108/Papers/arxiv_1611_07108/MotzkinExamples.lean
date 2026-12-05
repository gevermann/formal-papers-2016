module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Tien-Son Pham, Nguyen Van
   Tuyen, "On the existence of Pareto solutions for polynomial vector optimization problems",
   arXiv:1611.07108, https://arxiv.org/abs/1611.07108, DOI:
   https://doi.org/10.1007/s10107-018-1271-7. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1611_07108.PalaisSmaleProperness

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Motzkin Polynomial and Unbounded Vector Optimization Examples

Formalizes the three illustrative polynomial optimization examples in Section 4 under standard
Lean axioms for Do Sang Kim, Tien-Son Pham, and Nguyen Van Tuyen, *On the existence of Pareto
solutions for polynomial vector optimization problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.motzkinPoly`, `Papers.arxiv_1611_07108.motzkinMap`,
  `Papers.arxiv_1611_07108.motzkinMap_nonneg`,
  `Papers.arxiv_1611_07108.motzkinMap_preimage_zero`,
  `Papers.arxiv_1611_07108.paretoSolutions_motzkinMap`,
  `Papers.arxiv_1611_07108.motzkinMap_preimage_one`: the Motzkin polynomial
  $M(x_1, x_2) = x_1^2 x_2^4 + x_1^4 x_2^2 - 3 x_1^2 x_2^2 + 1$, its global nonnegativity,
  four-point zero locus, Pareto solution set, and non-compact level set $M^{-1}(1)$.
- `Papers.arxiv_1611_07108.isCompact_motzkinMap_preimage_of_lt_one`,
  `Papers.arxiv_1611_07108.card_connectedComponents_motzkinMap_preimage_of_pos_of_lt_one`,
  `Papers.arxiv_1611_07108.card_connectedComponents_motzkinMap_preimage_of_one_lt`,
  `Papers.arxiv_1611_07108.isProperAtSublevel_motzkinMap_iff`,
  `Papers.arxiv_1611_07108.one_mem_tangencyValuesAtInf_motzkinMap`: four compact connected
  ovals for $0 < t < 1$, four unbounded connected components for $t > 1$, sublevel properness
  iff $\bar t < 1$, and $1 \in T_\infty(M) \subseteq K_\infty(M) \subseteq \widetilde{K}_\infty(M)$.
- `Papers.arxiv_1611_07108.example42Map`,
  `Papers.arxiv_1611_07108.isProperMap_example42Map`,
  `Papers.arxiv_1611_07108.isBoundedSection_range_example42Map`,
  `Papers.arxiv_1611_07108.not_exists_lower_bound_example42Map`,
  `Papers.arxiv_1611_07108.paretoSolutions_example42Map`: proper polynomial map
  $f(x_1, x_2, x_3) = (x_1^2 + x_2^2 + x_3^2, x_3^3)$ with bounded sections, unboundedness from
  below, and Pareto solution ray $\{0\} \times \{0\} \times (-\infty, 0]$.
- `Papers.arxiv_1611_07108.example43Map`,
  `Papers.arxiv_1611_07108.range_example43Map`,
  `Papers.arxiv_1611_07108.not_isBoundedSection_range_example43Map_iff`,
  `Papers.arxiv_1611_07108.example43_bounded_section_ge_one_counterexample`,
  `Papers.arxiv_1611_07108.isProperAtSublevel_example43Map_one_one_zero`,
  `Papers.arxiv_1611_07108.neg_one_neg_one_zero_mem_paretoSolutions_example43Map`: polynomial
  map $f(x_1, x_2, x_3) = (x_1, x_2, M(x_1, x_2) + x_3^2)$, exact characterization of its
  unbounded image sections, sublevel properness at $(1, 1, 0)$, and Pareto optimality of
  $(-1, -1, 0)$.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`, Section 4 (lines 662–695):
- Example 4.1 (`\label{Example41}`, lines 664–675),
- Example 4.2 (lines 678–682),
- Example 4.3 (lines 686–695).

## Formalization notes

1. **Example 4.3 (`MAPR-D-17-00181_R2.tex`, line 692)**: The source remarks that for
   $f(x_1, x_2, x_3) = (x_1, x_2, M(x_1, x_2) + x_3^2)$, the section $[f(\mathbb{R}^3)]_t$ is
   unbounded for every $t = (t_1, t_2, t_3) \in \mathbb{R}^3$ with $t_3 \ge 1$. Because the first
   two coordinates of $f$ are $(x_1, x_2)$, when $t_1 < 0$ and $t_2 < 0$ any $y \in
   [f(\mathbb{R}^3)]_t$ satisfies $y_1 \le t_1 < 0$ and $y_2 \le t_2 < 0$, which bounds $y_1^2$
   and $y_2^2$ away from the coordinate axes $\{y_1 = 0\} \cup \{y_2 = 0\}$ along which $M$ takes
   the asymptotic value $1$; consequently $t_1^2 t_2^2 (y_1^2 + y_2^2 - 3) \le \max(0, t_3 - 1)$
   forces $[f(\mathbb{R}^3)]_t$ to be bounded (`example43_bounded_section_ge_one_counterexample`
   witnesses this at $t = (-2, -2, 81) \in f(\mathbb{R}^3)$). The sharp characterization
   (`not_isBoundedSection_range_example43Map_iff`) shows that $[f(\mathbb{R}^3)]_t$ is unbounded
   if and only if $t_3 \ge 1 \wedge (t_1 \ge 0 \vee t_2 \ge 0)$; this does not affect the
   subsequent conclusion at $\bar t = (1, 1, 0)$.
2. **Example 4.1 (`MAPR-D-17-00181_R2.tex`, line 674)**: The displayed set
   $M^{-1}(0) = \{(1, 1), (1, -1), (-1, 1), (-1, 1)\}$ has a harmless typographical repetition of
   $(-1, 1)$ in place of $(-1, -1)$ (`motzkinMap_preimage_zero_eq_quadruple`).
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma continuous_toLp_fun {m : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → Fin m → ℝ} (hg : ∀ i, Continuous fun x ↦ g x i) :
    Continuous fun x ↦ WithLp.toLp 2 (g x) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp (continuous_pi hg)

private lemma abs_apply_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, abs_nonneg (v i), sq_abs (v i)]

/-! ### 1. Example 4.1: The Motzkin Polynomial -/

section MotzkinExample

/-- The **Motzkin polynomial** $M(X_0, X_1) = X_0^2 X_1^4 + X_0^4 X_1^2 - 3 X_0^2 X_1^2 + 1$. -/
noncomputable def motzkinPoly : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 2 - C 3 * X 0 ^ 2 * X 1 ^ 2 + 1

theorem motzkinPoly_def :
    motzkinPoly = X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 2 - C 3 * X 0 ^ 2 * X 1 ^ 2 + 1 := rfl

/-- The scalar polynomial map $\mathbb{R}^2 \to \mathbb{R}^1$ associated with `motzkinPoly`. -/
noncomputable def motzkinMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  polyEvalMap ![motzkinPoly]

theorem motzkinMap_def : motzkinMap = polyEvalMap ![motzkinPoly] := rfl

@[simp, grind =]
theorem motzkinMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    motzkinMap x 0 = x 0 ^ 2 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 1 ^ 2 + 1 := by
  simp [motzkinMap, motzkinPoly]

/-- `motzkinMap` is a polynomial map $\mathbb{R}^2 \to \mathbb{R}^1$. -/
theorem isPolynomialMap_motzkinMap : IsPolynomialMap motzkinMap :=
  isPolynomialMap_polyEvalMap ![motzkinPoly]

/-- Nonnegative decomposition of the Motzkin polynomial:
$M(x_1, x_2) = x_1^2 x_2^2 (|x_1| - |x_2|)^2 + (|x_1 x_2| - 1)^2 (2 |x_1 x_2| + 1)$. -/
theorem motzkinMap_eq_sos_abs (x : EuclideanSpace ℝ (Fin 2)) :
    motzkinMap x 0 =
      x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 + (|x 0 * x 1| - 1) ^ 2 * (2 * |x 0 * x 1| + 1) := by
  have hx0 : x 0 ^ 4 = (|x 0| ^ 2) ^ 2 := by rw [sq_abs]; ring
  have hx1 : x 1 ^ 4 = (|x 1| ^ 2) ^ 2 := by rw [sq_abs]; ring
  rw [motzkinMap_apply, hx0, hx1, ← sq_abs (x 0), ← sq_abs (x 1), abs_mul]
  ring

/-- Shifted factorization $M(x_1, x_2) - 1 = x_1^2 x_2^2 (x_1^2 + x_2^2 - 3)$. -/
theorem motzkinMap_sub_one (x : EuclideanSpace ℝ (Fin 2)) :
    motzkinMap x 0 - 1 = x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - 3) := by
  rw [motzkinMap_apply]; ring

/-- The Motzkin polynomial is globally nonnegative on $\mathbb{R}^2$. -/
theorem motzkinMap_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ motzkinMap x 0 := by
  rw [motzkinMap_eq_sos_abs]; positivity

/-- The Motzkin polynomial vanishes at $x \in \mathbb{R}^2$ iff $|x_1| = 1$ and $|x_2| = 1$. -/
theorem motzkinMap_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    motzkinMap x 0 = 0 ↔ |x 0| = 1 ∧ |x 1| = 1 := by
  constructor
  · intro h0
    rw [motzkinMap_eq_sos_abs] at h0
    have hfac_pos : 0 < 2 * |x 0 * x 1| + 1 := by positivity
    have hterm1_nn : 0 ≤ x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 := by positivity
    have hterm2_nn : 0 ≤ (|x 0 * x 1| - 1) ^ 2 * (2 * |x 0 * x 1| + 1) := by positivity
    have hprod_eq : |x 0| * |x 1| = 1 := by
      have hsq0 : (|x 0 * x 1| - 1) ^ 2 = 0 := by
        nlinarith [mul_eq_zero.mp (show (|x 0 * x 1| - 1) ^ 2 * (2 * |x 0 * x 1| + 1) = 0 by
          linarith)]
      have habs1 : |x 0 * x 1| = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rwa [abs_mul] at habs1
    have hx0_ne : x 0 ≠ 0 := fun h ↦ by simp [h] at hprod_eq
    have hx1_ne : x 1 ≠ 0 := fun h ↦ by simp [h] at hprod_eq
    have hdiff0 : (|x 0| - |x 1|) ^ 2 = 0 := by
      have ht1 : x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp ht1).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hx0_ne) (pow_ne_zero 2 hx1_ne))
    have heq_abs : |x 0| = |x 1| := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
    rw [← heq_abs] at hprod_eq
    have hx0_one : |x 0| = 1 := by nlinarith [abs_nonneg (x 0)]
    exact ⟨hx0_one, heq_abs.symm.trans hx0_one⟩
  · rintro ⟨h0, h1⟩
    rw [motzkinMap_eq_sos_abs, abs_mul, h0, h1]; norm_num

/-- Zero locus $M^{-1}(0) = \{x \in \mathbb{R}^2 \mid |x_1| = 1 \wedge |x_2| = 1\}$. -/
theorem motzkinMap_preimage_zero :
    motzkinMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin 1))} = {x | |x 0| = 1 ∧ |x 1| = 1} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ← motzkinMap_eq_zero_iff]
  exact ⟨fun h ↦ congrArg (fun v ↦ v 0) h, fun h ↦ by ext i; fin_cases i; exact h⟩

/-- Explicit four-point representation
$M^{-1}(0) = \{(1, 1), (1, -1), (-1, 1), (-1, -1)\}$. -/
theorem motzkinMap_preimage_zero_eq_quadruple :
    motzkinMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin 1))} =
      {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
       WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]} := by
  ext x
  rw [motzkinMap_preimage_zero]
  simp only [mem_ofPred_eq, abs_eq (zero_le_one : (0 : ℝ) ≤ 1), mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨r0 | r0, r1 | r1⟩
    · exact Or.inl (by ext i; fin_cases i <;> assumption)
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> assumption))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> assumption)))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> assumption)))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- The Pareto value set of `motzkinMap` is $\{0\}$. -/
theorem paretoValues_motzkinMap : paretoValues motzkinMap = {0} := by
  have hx11 : motzkinMap (WithLp.toLp 2 ![1, 1]) = 0 := by
    ext i; fin_cases i; norm_num
  refine Subset.antisymm (fun t ht ↦ ?_) (singleton_subset_iff.mpr ?_)
  · rw [mem_paretoValues_iff_euclidLE] at ht
    have hsub : Set.range motzkinMap ⊆ nonnegOrthant 1 := by
      rintro _ ⟨x, rfl⟩ i; fin_cases i; exact motzkinMap_nonneg x
    have ht_nn : t ∈ nonnegOrthant 1 :=
      (isClosed_nonnegOrthant 1).closure_subset_iff.mpr hsub ht.1
    have h0_eq := ht.2 (WithLp.toLp 2 ![1, 1]) fun i ↦ by rw [hx11]; exact ht_nn i
    rw [hx11] at h0_eq; exact mem_singleton_iff.mpr h0_eq.symm
  · rw [mem_paretoValues_iff_euclidLE]
    refine ⟨subset_closure ⟨WithLp.toLp 2 ![1, 1], hx11⟩, fun x hle ↦ ?_⟩
    ext i; fin_cases i
    exact le_antisymm (hle 0) (motzkinMap_nonneg x)

/-- The Pareto solutions of `motzkinMap` coincide with $M^{-1}(0)$. -/
theorem paretoSolutions_motzkinMap :
    paretoSolutions motzkinMap = motzkinMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin 1))} := by
  rw [paretoSolutions_eq_preimage, paretoValues_motzkinMap]

/-- `motzkinMap` admits Pareto solutions (attaining its global infimum $0$ on $\mathbb{R}^2$). -/
theorem nonempty_paretoSolutions_motzkinMap : (paretoSolutions motzkinMap).Nonempty := by
  rw [paretoSolutions_motzkinMap, motzkinMap_preimage_zero]
  exact ⟨WithLp.toLp 2 ![1, 1], by simp⟩

/-- Explicit decomposition of the unit level set
$M^{-1}(1) = \{x_1 = 0\} \cup \{x_2 = 0\} \cup \{x_1^2 + x_2^2 = 3\}$. -/
theorem motzkinMap_preimage_one :
    motzkinMap ⁻¹' {WithLp.toLp 2 ![1]} =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + x 1 ^ 2 = 3} := by
  ext x
  have hiff : motzkinMap x = WithLp.toLp 2 ![1] ↔ motzkinMap x 0 - 1 = 0 := by
    constructor
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      dsimp at h0; linarith
    · intro h; ext i; fin_cases i; dsimp; linarith
  simp only [mem_preimage, mem_singleton_iff, hiff, motzkinMap_sub_one, mem_union, mem_ofPred_eq]
  constructor
  · intro hprod
    rcases mul_eq_zero.mp hprod with hxy | hcirc
    · rcases mul_eq_zero.mp hxy with hx0 | hx1
      · exact Or.inl (Or.inl (sq_eq_zero_iff.mp hx0))
      · exact Or.inl (Or.inr (sq_eq_zero_iff.mp hx1))
    · exact Or.inr (by linarith)
  · rintro ((hx0 | hx1) | hcirc)
    · simp [hx0]
    · simp [hx1]
    · rw [hcirc, sub_self, mul_zero]

/-- The level set $M^{-1}(1)$ is non-compact. -/
theorem not_isCompact_motzkinMap_preimage_one :
    ¬ IsCompact (motzkinMap ⁻¹' {WithLp.toLp 2 ![1]}) := fun hcomp ↦ by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcomp.isBounded
  let r : ℝ := max R 0 + 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
  have hx_mem : x ∈ motzkinMap ⁻¹' {WithLp.toLp 2 ![1]} := by
    rw [motzkinMap_preimage_one]; exact Or.inl (Or.inr rfl)
  have hd : dist x 0 ≤ R := hR hx_mem
  rw [dist_zero_right] at hd
  have hr : |r| ≤ ‖x‖ := abs_apply_le_norm x 0
  rw [abs_of_pos (by dsimp [r]; linarith [le_max_right R 0])] at hr
  dsimp [r] at hr; linarith [le_max_left R 0]

/-! #### Quadrant Decomposition and Level-Set Connected Components ($0 < t < 1$ and $1 < t$) -/

/-- Open coordinate quadrants $Q_{\pm, \pm} \subseteq \mathbb{R}^2$ indexed by `Bool × Bool`,
where `true` selects $> 0$ and `false` selects $< 0$. -/
def motzkinQuadrant (s : Bool × Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (if s.1 then 0 < x 0 else x 0 < 0) ∧ (if s.2 then 0 < x 1 else x 1 < 0)}

theorem motzkinQuadrant_def (s : Bool × Bool) :
    motzkinQuadrant s =
      {x | (if s.1 then 0 < x 0 else x 0 < 0) ∧ (if s.2 then 0 < x 1 else x 1 < 0)} := rfl

@[simp, grind =]
theorem mem_motzkinQuadrant_iff {s : Bool × Bool} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ motzkinQuadrant s ↔
      (if s.1 then 0 < x 0 else x 0 < 0) ∧ (if s.2 then 0 < x 1 else x 1 < 0) := Iff.rfl

private def signEps (b : Bool) : ℝ := if b then 1 else -1

private lemma signEps_sq (b : Bool) : (signEps b) ^ 2 = 1 := by cases b <;> norm_num [signEps]

private lemma signEps_mul_self (b : Bool) (r : ℝ) : signEps b * (signEps b * r) = r := by
  cases b <;> dsimp [signEps] <;> ring

private lemma signEps_pos_iff (b : Bool) (r : ℝ) :
    0 < signEps b * r ↔ (if b then 0 < r else r < 0) := by
  cases b <;> simp [signEps]

private noncomputable def quadrantFlipHomeomorph (s : Bool × Bool) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![signEps s.1 * x 0, signEps s.2 * x 1]
  invFun x := WithLp.toLp 2 ![signEps s.1 * x 0, signEps s.2 * x 1]
  left_inv x := by
    ext i; fin_cases i <;> exact signEps_mul_self _ _
  right_inv x := by
    ext i; fin_cases i <;> exact signEps_mul_self _ _
  continuous_toFun := by
    refine continuous_toLp_fun fun i ↦ ?_
    fin_cases i <;> exact continuous_const.mul (coordCLM 2 _).continuous
  continuous_invFun := by
    refine continuous_toLp_fun fun i ↦ ?_
    fin_cases i <;> exact continuous_const.mul (coordCLM 2 _).continuous

private lemma motzkinMap_quadrantFlipHomeomorph (s : Bool × Bool)
    (x : EuclideanSpace ℝ (Fin 2)) :
    motzkinMap (quadrantFlipHomeomorph s x) = motzkinMap x := by
  ext i; fin_cases i
  dsimp
  rw [motzkinMap_apply, motzkinMap_apply]
  have h02 : (signEps s.1 * x 0) ^ 2 = x 0 ^ 2 := by rw [mul_pow, signEps_sq, one_mul]
  have h12 : (signEps s.2 * x 1) ^ 2 = x 1 ^ 2 := by rw [mul_pow, signEps_sq, one_mul]
  have h04 : (signEps s.1 * x 0) ^ 4 = x 0 ^ 4 := by
    calc (signEps s.1 * x 0) ^ 4 = ((signEps s.1 * x 0) ^ 2) ^ 2 := by ring
      _ = x 0 ^ 4 := by rw [h02]; ring
  have h14 : (signEps s.2 * x 1) ^ 4 = x 1 ^ 4 := by
    calc (signEps s.2 * x 1) ^ 4 = ((signEps s.2 * x 1) ^ 2) ^ 2 := by ring
      _ = x 1 ^ 4 := by rw [h12]; ring
  dsimp [quadrantFlipHomeomorph]
  rw [h02, h12, h04, h14]

private lemma norm_quadrantFlipHomeomorph (s : Bool × Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖quadrantFlipHomeomorph s x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : ‖(quadrantFlipHomeomorph s x) 0‖ ^ 2 = ‖x 0‖ ^ 2 := by
    change ‖signEps s.1 * x 0‖ ^ 2 = ‖x 0‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, signEps_sq, one_mul]
  have h1 : ‖(quadrantFlipHomeomorph s x) 1‖ ^ 2 = ‖x 1‖ ^ 2 := by
    change ‖signEps s.2 * x 1‖ ^ 2 = ‖x 1‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, signEps_sq, one_mul]
  rw [h0, h1]

private lemma image_quadrantFlipHomeomorph_first_quadrant (s : Bool × Bool) (t : ℝ) :
    quadrantFlipHomeomorph s ''
        (motzkinQuadrant (true, true) ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) =
      motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxQ, hxM⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_motzkinQuadrant_iff] at hxQ ⊢
      dsimp at hxQ
      refine ⟨?_, ?_⟩
      · rw [← signEps_pos_iff s.1]
        change 0 < signEps s.1 * (signEps s.1 * x 0)
        rw [signEps_mul_self]; exact hxQ.1
      · rw [← signEps_pos_iff s.2]
        change 0 < signEps s.2 * (signEps s.2 * x 1)
        rw [signEps_mul_self]; exact hxQ.2
    · simpa [motzkinMap_quadrantFlipHomeomorph] using hxM
  · rintro ⟨hyQ, hyM⟩
    refine ⟨quadrantFlipHomeomorph s y, ⟨?_, ?_⟩, (quadrantFlipHomeomorph s).left_inv y⟩
    · rw [mem_motzkinQuadrant_iff] at hyQ ⊢
      exact ⟨(signEps_pos_iff s.1 (y 0)).mpr hyQ.1, (signEps_pos_iff s.2 (y 1)).mpr hyQ.2⟩
    · simpa [motzkinMap_quadrantFlipHomeomorph] using hyM

private noncomputable def motzkinCubic (t u : ℝ) : ℝ := -2 * u ^ 3 + 3 * u ^ 2 + (t - 1)

private noncomputable def motzkinRadicand (t u : ℝ) : ℝ := (t - 1) / u ^ 2 + 3 - 2 * u

private noncomputable def motzkinInterval (t : ℝ) : Set ℝ :=
  {u | 0 < u ∧ 0 ≤ motzkinCubic t u}

private noncomputable def posQuadrantParam (u d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(d + √(d ^ 2 + 4 * u)) / 2, (-d + √(d ^ 2 + 4 * u)) / 2]

private noncomputable def motzkinBranchPos (t u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  posQuadrantParam u (√(motzkinRadicand t u))

private noncomputable def motzkinBranchNeg (t u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  posQuadrantParam u (-√(motzkinRadicand t u))

private lemma motzkinCubic_eq_sq_mul_radicand {t u : ℝ} (hu : 0 < u) :
    motzkinCubic t u = u ^ 2 * motzkinRadicand t u := by
  dsimp [motzkinCubic, motzkinRadicand]
  have hu0 : u ≠ 0 := hu.ne'
  field_simp [hu0]; ring

private lemma isConnected_motzkinInterval {t : ℝ} (ht : 0 < t) :
    IsConnected (motzkinInterval t) := by
  refine ⟨⟨1, zero_lt_one, by dsimp [motzkinCubic]; linarith⟩, ?_⟩
  refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb w hw ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le ha.1 hw.1
  refine ⟨hw_pos, ?_⟩
  rcases eq_or_lt_of_le hw.1 with rfl | haw
  · exact ha.2
  rcases eq_or_lt_of_le hw.2 with rfl | hwb
  · exact hb.2
  have hdiff : ∀ x y : ℝ, motzkinCubic t y - motzkinCubic t x =
      (y - x) * (x * (3 - 2 * x - y) + y * (3 - x - 2 * y)) := fun x y ↦ by
    dsimp [motzkinCubic]; ring
  by_cases hw1 : w ≤ 1
  · have hpos1 : 0 < a * (3 - 2 * a - w) := mul_pos ha.1 (by linarith)
    have hnn2 : 0 ≤ w * (3 - a - 2 * w) := mul_nonneg hw_pos.le (by linarith)
    have hgt : 0 < motzkinCubic t w - motzkinCubic t a := by
      rw [hdiff]; exact mul_pos (sub_pos.mpr haw) (by linarith)
    linarith [ha.2]
  · push Not at hw1
    have hneg1 : w * (3 - 2 * w - b) < 0 := mul_neg_of_pos_of_neg hw_pos (by linarith)
    have hneg2 : b * (3 - w - 2 * b) < 0 := mul_neg_of_pos_of_neg hb.1 (by linarith)
    have hlt : motzkinCubic t b - motzkinCubic t w < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hwb) (by linarith)
    linarith [hb.2]

private lemma exists_root_mem_motzkinInterval {t : ℝ} (ht : 0 < t) :
    ∃ u ∈ motzkinInterval t, motzkinRadicand t u = 0 := by
  have hcont : ContinuousOn (motzkinCubic t) (Set.Icc 1 (t + 2)) :=
    (((continuous_const.mul (continuous_id.pow 3)).add
      (continuous_const.mul (continuous_id.pow 2))).add continuous_const).continuousOn
  have h1 : 0 ≤ motzkinCubic t 1 := by dsimp [motzkinCubic]; linarith
  have h2 : motzkinCubic t (t + 2) ≤ 0 := by
    have hexp : motzkinCubic t (t + 2) = -2 * t ^ 3 - 9 * t ^ 2 - 11 * t - 5 := by
      dsimp [motzkinCubic]; ring
    rw [hexp]; nlinarith [pow_pos ht 3, sq_nonneg t]
  obtain ⟨u, huIcc, hu0⟩ :=
    intermediate_value_Icc' (by linarith : (1 : ℝ) ≤ t + 2) hcont ⟨h2, h1⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one huIcc.1
  refine ⟨u, ⟨hu_pos, hu0.symm.le⟩, ?_⟩
  have hmul := motzkinCubic_eq_sq_mul_radicand (t := t) hu_pos
  rw [hu0] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero 2 hu_pos.ne')

private lemma posQuadrantParam_props {u d : ℝ} (hu : 0 < u) :
    posQuadrantParam u d ∈ motzkinQuadrant (true, true) ∧
      (posQuadrantParam u d) 0 * (posQuadrantParam u d) 1 = u ∧
      (posQuadrantParam u d) 0 ^ 2 + (posQuadrantParam u d) 1 ^ 2 = d ^ 2 + 2 * u := by
  have hdisc_gt : d ^ 2 < d ^ 2 + 4 * u := by linarith
  have hdisc_nn : 0 ≤ d ^ 2 + 4 * u := by positivity
  have habs_lt : |d| < √(d ^ 2 + 4 * u) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) hdisc_gt
  have h0_pos : 0 < (d + √(d ^ 2 + 4 * u)) / 2 := by linarith [neg_abs_le d]
  have h1_pos : 0 < (-d + √(d ^ 2 + 4 * u)) / 2 := by linarith [le_abs_self d]
  have hsq : √(d ^ 2 + 4 * u) ^ 2 = d ^ 2 + 4 * u := Real.sq_sqrt hdisc_nn
  refine ⟨⟨h0_pos, h1_pos⟩, ?_, ?_⟩
  · change ((d + √(d ^ 2 + 4 * u)) / 2) * ((-d + √(d ^ 2 + 4 * u)) / 2) = u
    nlinarith [hsq]
  · change ((d + √(d ^ 2 + 4 * u)) / 2) ^ 2 + ((-d + √(d ^ 2 + 4 * u)) / 2) ^ 2 = d ^ 2 + 2 * u
    nlinarith [hsq]

private lemma first_quadrant_preimage_eq_union_branches (t : ℝ) :
    motzkinQuadrant (true, true) ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} =
      motzkinBranchPos t '' motzkinInterval t ∪ motzkinBranchNeg t '' motzkinInterval t := by
  ext x
  constructor
  · rintro ⟨hxQ, hxM⟩
    rw [mem_motzkinQuadrant_iff] at hxQ; dsimp at hxQ
    have hxM0 : motzkinMap x 0 = t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxM
    let u : ℝ := x 0 * x 1
    let d : ℝ := x 0 - x 1
    have hu_pos : 0 < u := mul_pos hxQ.1 hxQ.2
    have hsub := motzkinMap_sub_one x
    rw [hxM0] at hsub
    have hd_sq_eq : u ^ 2 * (d ^ 2 + 2 * u - 3) = t - 1 := by
      dsimp [u, d]; linear_combination -hsub
    have hd_rad : d ^ 2 = motzkinRadicand t u := by
      dsimp [motzkinRadicand]
      have hu0 : u ≠ 0 := hu_pos.ne'
      field_simp [hu0]; linear_combination hd_sq_eq
    have hrad_nn : 0 ≤ motzkinRadicand t u := hd_rad ▸ sq_nonneg d
    have hu_mem : u ∈ motzkinInterval t := by
      refine ⟨hu_pos, ?_⟩
      rw [motzkinCubic_eq_sq_mul_radicand hu_pos]
      exact mul_nonneg (sq_nonneg u) hrad_nn
    have hparam_x : posQuadrantParam u d = x := by
      have hdisc : d ^ 2 + 4 * u = (x 0 + x 1) ^ 2 := by dsimp [u, d]; ring
      have hsqrt : √(d ^ 2 + 4 * u) = x 0 + x 1 := by
        rw [hdisc, Real.sqrt_sq (by linarith [hxQ.1, hxQ.2])]
      ext i; fin_cases i
      · change (d + √(d ^ 2 + 4 * u)) / 2 = x 0
        rw [hsqrt]; dsimp [d]; ring
      · change (-d + √(d ^ 2 + 4 * u)) / 2 = x 1
        rw [hsqrt]; dsimp [d]; ring
    have hd_abs : d = √(motzkinRadicand t u) ∨ d = -√(motzkinRadicand t u) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hd_rad, Real.sq_sqrt hrad_nn])
    rcases hd_abs with hd_pos | hd_neg
    · refine Or.inl ⟨u, hu_mem, ?_⟩
      dsimp [motzkinBranchPos]; rw [← hd_pos, hparam_x]
    · refine Or.inr ⟨u, hu_mem, ?_⟩
      dsimp [motzkinBranchNeg]; rw [← hd_neg, hparam_x]
  · have hbranch : ∀ (u : ℝ) (hu : u ∈ motzkinInterval t) (sgn : ℝ), sgn ^ 2 = 1 →
        posQuadrantParam u (sgn * √(motzkinRadicand t u)) ∈
          motzkinQuadrant (true, true) ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} := by
      intro u hu sgn hsgn
      have hrad_nn : 0 ≤ motzkinRadicand t u := by
        have hc := hu.2
        rw [motzkinCubic_eq_sq_mul_radicand hu.1] at hc
        exact nonneg_of_mul_nonneg_right hc (sq_pos_of_pos hu.1)
      obtain ⟨hQ, hprod, hsumsq⟩ := posQuadrantParam_props hu.1 (d := sgn * √(motzkinRadicand t u))
      refine ⟨hQ, ?_⟩
      rw [mem_preimage, mem_singleton_iff]; ext i; fin_cases i
      have hsub := motzkinMap_sub_one (posQuadrantParam u (sgn * √(motzkinRadicand t u)))
      have hprod_sq : (posQuadrantParam u (sgn * √(motzkinRadicand t u))) 0 ^ 2 *
          (posQuadrantParam u (sgn * √(motzkinRadicand t u))) 1 ^ 2 = u ^ 2 := by
        linear_combination (posQuadrantParam u (sgn * √(motzkinRadicand t u)) 0 *
          posQuadrantParam u (sgn * √(motzkinRadicand t u)) 1 + u) * hprod
      have hd_sq : (sgn * √(motzkinRadicand t u)) ^ 2 = motzkinRadicand t u := by
        rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hrad_nn]
      rw [hprod_sq, hsumsq, hd_sq] at hsub
      have hval : u ^ 2 * (motzkinRadicand t u + 2 * u - 3) = t - 1 := by
        dsimp [motzkinRadicand]
        have hu0 : u ≠ 0 := hu.1.ne'
        field_simp [hu0]; ring
      change motzkinMap (posQuadrantParam u (sgn * √(motzkinRadicand t u))) 0 = t
      linarith
    rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · simpa [motzkinBranchPos] using hbranch u hu 1 (by norm_num)
    · simpa [motzkinBranchNeg] using hbranch u hu (-1) (by norm_num)

private lemma continuousOn_motzkinRadicand (t : ℝ) :
    ContinuousOn (motzkinRadicand t) (motzkinInterval t) := by
  refine ((ContinuousOn.div continuousOn_const (continuous_id.pow 2).continuousOn
    fun u (hu : u ∈ motzkinInterval t) ↦ pow_ne_zero 2 hu.1.ne').add continuousOn_const).sub
    (continuous_const.mul continuous_id).continuousOn

private lemma continuous_posQuadrantParam :
    Continuous (fun p : ℝ × ℝ ↦ posQuadrantParam p.1 p.2) := by
  have hdisc : Continuous (fun p : ℝ × ℝ ↦ √(p.2 ^ 2 + 4 * p.1)) :=
    ((continuous_snd.pow 2).add (continuous_const.mul continuous_fst)).sqrt
  refine continuous_toLp_fun fun i ↦ ?_
  fin_cases i
  · exact (continuous_snd.add hdisc).div_const 2
  · exact (continuous_snd.neg.add hdisc).div_const 2

/-- For every $t > 0$ and every open quadrant $Q_{\pm, \pm}$, the quadrant intersection
$Q_{\pm, \pm} \cap M^{-1}(t)$ is connected and nonempty. -/
theorem isConnected_motzkinQuadrant_inter_preimage {t : ℝ} (ht0 : 0 < t) (s : Bool × Bool) :
    IsConnected (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := by
  suffices hfirst : IsConnected
      (motzkinQuadrant (true, true) ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) by
    rw [← image_quadrantFlipHomeomorph_first_quadrant s t]
    exact (quadrantFlipHomeomorph s).isConnected_image.mpr hfirst
  rw [first_quadrant_preimage_eq_union_branches t]
  have hI : IsConnected (motzkinInterval t) := isConnected_motzkinInterval ht0
  have hsqrt_cont : ContinuousOn (fun u ↦ √(motzkinRadicand t u)) (motzkinInterval t) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_motzkinRadicand t)
  have hpos_cont : ContinuousOn (motzkinBranchPos t) (motzkinInterval t) :=
    continuous_posQuadrantParam.comp_continuousOn (continuousOn_id.prodMk hsqrt_cont)
  have hneg_cont : ContinuousOn (motzkinBranchNeg t) (motzkinInterval t) :=
    continuous_posQuadrantParam.comp_continuousOn (continuousOn_id.prodMk hsqrt_cont.neg)
  refine (hI.image _ hpos_cont).union ?_ (hI.image _ hneg_cont)
  obtain ⟨u₀, hu₀, hrad₀⟩ := exists_root_mem_motzkinInterval ht0
  refine ⟨motzkinBranchPos t u₀, ⟨u₀, hu₀, rfl⟩, ⟨u₀, hu₀, ?_⟩⟩
  dsimp [motzkinBranchPos, motzkinBranchNeg]
  rw [hrad₀, Real.sqrt_zero, neg_zero]

/-- For every $t > 0$ and every open quadrant $Q_{\pm, \pm}$, $Q_{\pm, \pm} \cap M^{-1}(t)$ is
nonempty. -/
theorem nonempty_motzkinQuadrant_inter_preimage {t : ℝ} (ht0 : 0 < t) (s : Bool × Bool) :
    (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}).Nonempty :=
  (isConnected_motzkinQuadrant_inter_preimage ht0 s).nonempty

private lemma coords_ne_zero_of_motzkinMap_ne_one {x : EuclideanSpace ℝ (Fin 2)}
    (hne : motzkinMap x 0 ≠ 1) : x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  have hsub := motzkinMap_sub_one x
  refine ⟨fun hx0 ↦ hne (by rw [hx0] at hsub; linarith),
    fun hx1 ↦ hne (by rw [hx1] at hsub; linarith)⟩

/-- For every $t > 0$ with $t \ne 1$, the level set $M^{-1}(t)$ has exactly $4$ connected
components, one in each open quadrant $Q_{\pm, \pm}$. -/
theorem card_connectedComponents_motzkinMap_preimage_of_pos_of_ne_one {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≠ 1) :
    Nat.card (ConnectedComponents ↥(motzkinMap ⁻¹' {WithLp.toLp 2 ![t]})) = 4 := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}
  let U : Bool × Bool → Set ↥L := fun s ↦ {x : ↥L | x.1 ∈ motzkinQuadrant s}
  have hx_nz : ∀ x : ↥L, x.1 0 ≠ 0 ∧ x.1 1 ≠ 0 := fun x ↦
    coords_ne_zero_of_motzkinMap_ne_one (by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) x.2
      dsimp at h; rw [h]; exact ht1)
  have hclopen : ∀ s : Bool × Bool, IsClopen (U s) := fun s ↦ by
    refine ⟨?_, ?_⟩
    · have hclosed0 : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
          if s.1 then 0 ≤ y 0 else y 0 ≤ 0} := by
        cases s.1 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact isClosed_le (coordCLM 2 0).continuous continuous_const
        · exact isClosed_le continuous_const (coordCLM 2 0).continuous
      have hclosed1 : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
          if s.2 then 0 ≤ y 1 else y 1 ≤ 0} := by
        cases s.2 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact isClosed_le (coordCLM 2 1).continuous continuous_const
        · exact isClosed_le continuous_const (coordCLM 2 1).continuous
      have heq : U s = Subtype.val ⁻¹' ({y | if s.1 then 0 ≤ y 0 else y 0 ≤ 0} ∩
          {y | if s.2 then 0 ≤ y 1 else y 1 ≤ 0}) := by
        ext x
        obtain ⟨hne0, hne1⟩ := hx_nz x
        simp only [U, mem_ofPred_eq, mem_motzkinQuadrant_iff, mem_preimage, mem_inter_iff]
        refine and_congr ?_ ?_
        · cases s.1 <;> simp [lt_iff_le_and_ne, hne0, hne0.symm]
        · cases s.2 <;> simp [lt_iff_le_and_ne, hne1, hne1.symm]
      rw [heq]; exact (hclosed0.inter hclosed1).preimage continuous_subtype_val
    · have hopen0 : IsOpen {y : EuclideanSpace ℝ (Fin 2) |
          if s.1 then 0 < y 0 else y 0 < 0} := by
        cases s.1 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact isOpen_lt (coordCLM 2 0).continuous continuous_const
        · exact isOpen_lt continuous_const (coordCLM 2 0).continuous
      have hopen1 : IsOpen {y : EuclideanSpace ℝ (Fin 2) |
          if s.2 then 0 < y 1 else y 1 < 0} := by
        cases s.2 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
        · exact isOpen_lt (coordCLM 2 1).continuous continuous_const
        · exact isOpen_lt continuous_const (coordCLM 2 1).continuous
      exact (hopen0.inter hopen1).preimage continuous_subtype_val
  have hdisj : Pairwise (Disjoint on U) := by
    intro s₁ s₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext
    · cases hs1 : s₁.1 <;> cases hs2 : s₂.1
      · rfl
      · exfalso; have h1 := hx1.1; have h2 := hx2.1; simp [hs1, hs2] at h1 h2; linarith
      · exfalso; have h1 := hx1.1; have h2 := hx2.1; simp [hs1, hs2] at h1 h2; linarith
      · rfl
    · cases hs1 : s₁.2 <;> cases hs2 : s₂.2
      · rfl
      · exfalso; have h1 := hx1.2; have h2 := hx2.2; simp [hs1, hs2] at h1 h2; linarith
      · exfalso; have h1 := hx1.2; have h2 := hx2.2; simp [hs1, hs2] at h1 h2; linarith
      · rfl
  have hunion : ⋃ s, U s = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨hne0, hne1⟩ := hx_nz x
    refine ⟨(decide (0 < x.1 0), decide (0 < x.1 1)), ?_, ?_⟩
    · by_cases h0 : 0 < x.1 0
      · simp [h0]
      · simp [h0, lt_of_le_of_ne (not_lt.mp h0) hne0]
    · by_cases h1 : 0 < x.1 1
      · simp [h1]
      · simp [h1, lt_of_le_of_ne (not_lt.mp h1) hne1]
  have hconn : ∀ s : Bool × Bool, IsConnected (U s) := fun s ↦ by
    have himg : Subtype.val '' U s = motzkinQuadrant s ∩ L := by
      ext y; simp only [U, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        exists_prop, mem_ofPred_eq, mem_inter_iff]
      exact and_comm
    have hc := isConnected_motzkinQuadrant_inter_preimage ht0 s
    rw [← himg] at hc
    exact ⟨Set.image_nonempty.mp hc.1, Topology.IsInducing.subtypeVal.isPreconnected_image.mp hc.2⟩
  have hequiv : ConnectedComponents ↥L ≃ Bool × Bool :=
    ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion hconn
  rw [Nat.card_congr hequiv]
  simp

private lemma norm_le_two_of_motzkinMap_lt_one {x : EuclideanSpace ℝ (Fin 2)}
    (hlt : motzkinMap x 0 < 1) : ‖x‖ ≤ 2 := by
  have hsub := motzkinMap_sub_one x
  have hneg : x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - 3) < 0 := by linarith
  have hcirc : x 0 ^ 2 + x 1 ^ 2 < 3 := by
    by_contra hge; push Not at hge
    have hnn : 0 ≤ x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - 3) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    linarith
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg x]

/-- For every $t < 1$, the level set $M^{-1}(t)$ is compact. -/
theorem isCompact_motzkinMap_preimage_of_lt_one {t : ℝ} (ht1 : t < 1) :
    IsCompact (motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_singleton.preimage isPolynomialMap_motzkinMap.continuous)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx0 : motzkinMap x 0 = t := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
  exact norm_le_two_of_motzkinMap_lt_one (hx0.trans_lt ht1)

/-- For every $t < 1$ and every quadrant $Q_{\pm, \pm}$, $Q_{\pm, \pm} \cap M^{-1}(t)$ is
compact. -/
theorem isCompact_motzkinQuadrant_inter_preimage_of_lt_one {t : ℝ} (ht1 : t < 1)
    (s : Bool × Bool) :
    IsCompact (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := by
  have heq : motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} =
      ({y : EuclideanSpace ℝ (Fin 2) | if s.1 then 0 ≤ y 0 else y 0 ≤ 0} ∩
       {y : EuclideanSpace ℝ (Fin 2) | if s.2 then 0 ≤ y 1 else y 1 ≤ 0}) ∩
      motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} := by
    ext x
    simp only [mem_inter_iff, mem_motzkinQuadrant_iff, mem_preimage, mem_singleton_iff,
      mem_ofPred_eq]
    refine and_congr_left fun hx ↦ ?_
    have hx0_eq : motzkinMap x 0 = t := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
    obtain ⟨hne0, hne1⟩ := coords_ne_zero_of_motzkinMap_ne_one (hx0_eq.trans_lt ht1).ne
    refine and_congr ?_ ?_
    · cases s.1 <;> simp [lt_iff_le_and_ne, hne0, hne0.symm]
    · cases s.2 <;> simp [lt_iff_le_and_ne, hne1, hne1.symm]
  rw [heq]
  have hclosed0 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | if s.1 then 0 ≤ y 0 else y 0 ≤ 0} := by
    cases s.1 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact isClosed_le (coordCLM 2 0).continuous continuous_const
    · exact isClosed_le continuous_const (coordCLM 2 0).continuous
  have hclosed1 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | if s.2 then 0 ≤ y 1 else y 1 ≤ 0} := by
    cases s.2 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact isClosed_le (coordCLM 2 1).continuous continuous_const
    · exact isClosed_le continuous_const (coordCLM 2 1).continuous
  exact (isCompact_motzkinMap_preimage_of_lt_one ht1).inter_left (hclosed0.inter hclosed1)

/-- For $0 < t < 1$, the level set $M^{-1}(t)$ has exactly $4$ connected components (four ovals).
-/
theorem card_connectedComponents_motzkinMap_preimage_of_pos_of_lt_one {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    Nat.card (ConnectedComponents ↥(motzkinMap ⁻¹' {WithLp.toLp 2 ![t]})) = 4 :=
  card_connectedComponents_motzkinMap_preimage_of_pos_of_ne_one ht0 ht1.ne

/-- Complete oval decomposition for $0 < t < 1$: $M^{-1}(t)$ is compact, has $4$ connected
components, and meets each open quadrant $Q_{\pm, \pm}$ in a nonempty compact connected set. -/
theorem motzkinMap_levelSet_ovals {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsCompact (motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) ∧
      Nat.card (ConnectedComponents ↥(motzkinMap ⁻¹' {WithLp.toLp 2 ![t]})) = 4 ∧
      ∀ s : Bool × Bool,
        IsConnected (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) ∧
        IsCompact (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) :=
  ⟨isCompact_motzkinMap_preimage_of_lt_one ht1,
   card_connectedComponents_motzkinMap_preimage_of_pos_of_lt_one ht0 ht1,
   fun s ↦ ⟨isConnected_motzkinQuadrant_inter_preimage ht0 s,
     isCompact_motzkinQuadrant_inter_preimage_of_lt_one ht1 s⟩⟩

/-- For $t > 1$ and every open quadrant $Q_{\pm, \pm}$, $Q_{\pm, \pm} \cap M^{-1}(t)$ is
unbounded. -/
theorem not_isBounded_motzkinQuadrant_inter_preimage_of_one_lt {t : ℝ} (ht1 : 1 < t)
    (s : Bool × Bool) :
    ¬ Bornology.IsBounded (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := by
  intro hbdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  let M : ℝ := max (2 * max R 0 + 2) (√(t - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := √(t - 1) / M
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht1)) hM_pos
  have hδ_le_one : δ ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) hM_pos.le
  have hδ_mem : δ ∈ motzkinInterval t := by
    refine ⟨hδ_pos, ?_⟩
    have hexp : motzkinCubic t δ = δ ^ 2 * (3 - 2 * δ) + (t - 1) := by
      dsimp [motzkinCubic]; ring
    rw [hexp]
    have hnn : 0 ≤ δ ^ 2 * (3 - 2 * δ) := mul_nonneg (sq_nonneg δ) (by linarith)
    linarith
  have hx_first : motzkinBranchPos t δ ∈
      motzkinQuadrant (true, true) ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} := by
    rw [first_quadrant_preimage_eq_union_branches t]
    exact Or.inl ⟨δ, hδ_mem, rfl⟩
  let y : EuclideanSpace ℝ (Fin 2) := quadrantFlipHomeomorph s (motzkinBranchPos t δ)
  have hy_mem : y ∈ motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]} := by
    rw [← image_quadrantFlipHomeomorph_first_quadrant s t]
    exact ⟨motzkinBranchPos t δ, hx_first, rfl⟩
  have hd_R : dist y 0 ≤ R := hR hy_mem
  rw [dist_zero_right, norm_quadrantFlipHomeomorph] at hd_R
  have hrad_ge : M ^ 2 < motzkinRadicand t δ := by
    have hquot : (t - 1) / δ ^ 2 = M ^ 2 := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt (sub_pos.mpr ht1).le]
      field_simp [(sub_pos.mpr ht1).ne', hM_pos.ne']
    dsimp [motzkinRadicand]
    linarith
  have hsqrt_gt : M < √(motzkinRadicand t δ) := by
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hrad_ge
  let d : ℝ := √(motzkinRadicand t δ)
  have hd_pos : 0 < d := lt_trans hM_pos hsqrt_gt
  have hx0_gt : d < (motzkinBranchPos t δ) 0 := by
    change d < (d + √(d ^ 2 + 4 * δ)) / 2
    have hgt : d < √(d ^ 2 + 4 * δ) := by
      nth_rw 1 [← Real.sqrt_sq hd_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
    linarith
  have hnorm_ge : |(motzkinBranchPos t δ) 0| ≤ ‖motzkinBranchPos t δ‖ :=
    abs_apply_le_norm _ 0
  rw [abs_of_pos (lt_trans hd_pos hx0_gt)] at hnorm_ge
  have hM_ge : 2 * max R 0 + 2 ≤ M := le_max_left _ _
  linarith [le_max_left R 0, le_max_right R 0]

/-- For $t > 1$ and every open quadrant $Q_{\pm, \pm}$, $Q_{\pm, \pm} \cap M^{-1}(t)$ is
non-compact. -/
theorem not_isCompact_motzkinQuadrant_inter_preimage_of_one_lt {t : ℝ} (ht1 : 1 < t)
    (s : Bool × Bool) :
    ¬ IsCompact (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := fun hcomp ↦
  not_isBounded_motzkinQuadrant_inter_preimage_of_one_lt ht1 s hcomp.isBounded

/-- For $t > 1$, the level set $M^{-1}(t)$ is non-compact. -/
theorem not_isCompact_motzkinMap_preimage_of_one_lt {t : ℝ} (ht1 : 1 < t) :
    ¬ IsCompact (motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) := fun hcomp ↦
  not_isBounded_motzkinQuadrant_inter_preimage_of_one_lt ht1 (true, true)
    (hcomp.isBounded.subset inter_subset_right)

/-- For $t > 1$, the level set $M^{-1}(t)$ has exactly $4$ connected components. -/
theorem card_connectedComponents_motzkinMap_preimage_of_one_lt {t : ℝ} (ht1 : 1 < t) :
    Nat.card (ConnectedComponents ↥(motzkinMap ⁻¹' {WithLp.toLp 2 ![t]})) = 4 :=
  card_connectedComponents_motzkinMap_preimage_of_pos_of_ne_one (lt_trans zero_lt_one ht1) ht1.ne'

/-- Complete level-set decomposition for $t > 1$: $M^{-1}(t)$ has $4$ connected components and
meets each open quadrant $Q_{\pm, \pm}$ in a nonempty connected non-compact (unbounded) set. -/
theorem motzkinMap_levelSet_noncompact_components {t : ℝ} (ht1 : 1 < t) :
    Nat.card (ConnectedComponents ↥(motzkinMap ⁻¹' {WithLp.toLp 2 ![t]})) = 4 ∧
      ∀ s : Bool × Bool,
        IsConnected (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) ∧
        ¬ Bornology.IsBounded (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) ∧
        ¬ IsCompact (motzkinQuadrant s ∩ motzkinMap ⁻¹' {WithLp.toLp 2 ![t]}) :=
  ⟨card_connectedComponents_motzkinMap_preimage_of_one_lt ht1,
   fun s ↦ ⟨isConnected_motzkinQuadrant_inter_preimage (lt_trans zero_lt_one ht1) s,
     not_isBounded_motzkinQuadrant_inter_preimage_of_one_lt ht1 s,
     not_isCompact_motzkinQuadrant_inter_preimage_of_one_lt ht1 s⟩⟩

/-! #### Sublevel Properness and Asymptotic Values of `motzkinMap` -/

/-- `motzkinMap` is proper at sublevel $\bar t \in \mathbb{R}^1$ if and only if $\bar t_0 < 1$. -/
theorem isProperAtSublevel_motzkinMap_iff (tbar : EuclideanSpace ℝ (Fin 1)) :
    IsProperAtSublevel motzkinMap tbar ↔ tbar 0 < 1 := by
  constructor
  · intro hprop
    by_contra hge; push Not at hge
    have hsub : ({WithLp.toLp 2 ![1]} : Set (EuclideanSpace ℝ (Fin 1))) ⊆ sectionAt Set.univ tbar :=
      singleton_subset_iff.mpr ⟨trivial, fun i ↦ by fin_cases i; exact hge⟩
    exact not_isCompact_motzkinMap_preimage_one (hprop _ hsub isCompact_singleton)
  · intro hlt A hA_sub hA_comp
    refine Metric.isCompact_of_isClosed_isBounded
      (hA_comp.isClosed.preimage isPolynomialMap_motzkinMap.continuous)
      ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun x hx ↦ ?_⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_two_of_motzkinMap_lt_one (((hA_sub hx).2 0).trans_lt hlt)

private lemma gradient_motzkinMap (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ motzkinMap y 0) x =
      WithLp.toLp 2 ![2 * x 0 * x 1 ^ 4 + 4 * x 0 ^ 3 * x 1 ^ 2 - 6 * x 0 * x 1 ^ 2,
                      4 * x 0 ^ 2 * x 1 ^ 3 + 2 * x 0 ^ 4 * x 1 - 6 * x 0 ^ 2 * x 1] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ motzkinMap y 0) =
      fun y ↦ MvPolynomial.eval y.ofLp motzkinPoly := rfl
  rw [heq, gradient_mvPolynomial_eval]
  ext j; fin_cases j <;> simp [motzkinPoly] <;> ring

/-- The value $1$ belongs to the tangency value set at infinity $T_\infty(M)$. -/
theorem one_mem_tangencyValuesAtInf_motzkinMap :
    WithLp.toLp 2 ![1] ∈ tangencyValuesAtInf motzkinMap := by
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k + 1 : ℝ), 0]
  refine mem_tangencyValuesAtInf_iff.mpr ⟨xSeq, fun k ↦ ?_, ?_, ?_⟩
  · rw [mem_tangencyVariety_iff]
    refine ⟨![1], 0, Or.inl fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, one_smul, zero_smul, add_zero, gradient_motzkinMap]
    ext j; fin_cases j <;> simp [xSeq]
  · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    calc (k : ℝ) ≤ |(k + 1 : ℝ)| := by rw [abs_of_pos (by positivity)]; linarith
      _ = |xSeq k 0| := rfl
      _ ≤ ‖xSeq k‖ := abs_apply_le_norm (xSeq k) 0
  · have hconst : (fun k ↦ motzkinMap (xSeq k)) = fun _ ↦ WithLp.toLp 2 ![1] := by
      ext k i; fin_cases i; simp [xSeq]
    rw [hconst]; exact tendsto_const_nhds

/-- The value $1$ belongs to the weak Palais–Smale value set at infinity $K_\infty(M)$. -/
theorem one_mem_weakPalaisSmaleValuesAtInf_motzkinMap :
    WithLp.toLp 2 ![1] ∈ weakPalaisSmaleValuesAtInf motzkinMap := by
  have hsub := isPolynomialMap_motzkinMap.tangencySublevel_subset_weakPalaisSmaleSublevel le_rfl ⊤
  rw [tangencySublevel_top_eq] at hsub
  exact hsub one_mem_tangencyValuesAtInf_motzkinMap

/-- The value $1$ belongs to the Palais–Smale value set at infinity $\widetilde{K}_\infty(M)$. -/
theorem one_mem_palaisSmaleValuesAtInf_motzkinMap :
    WithLp.toLp 2 ![1] ∈ palaisSmaleValuesAtInf motzkinMap :=
  weakPalaisSmaleSublevel_subset_palaisSmaleSublevel motzkinMap ⊤
    one_mem_weakPalaisSmaleValuesAtInf_motzkinMap

/-- The tangency value set at infinity $T_\infty(M)$ is nonempty. -/
theorem tangencyValuesAtInf_motzkinMap_ne_empty : tangencyValuesAtInf motzkinMap ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨_, one_mem_tangencyValuesAtInf_motzkinMap⟩

/-- The weak Palais–Smale value set at infinity $K_\infty(M)$ is nonempty. -/
theorem weakPalaisSmaleValuesAtInf_motzkinMap_ne_empty :
    weakPalaisSmaleValuesAtInf motzkinMap ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨_, one_mem_weakPalaisSmaleValuesAtInf_motzkinMap⟩

/-- The Palais–Smale value set at infinity $\widetilde{K}_\infty(M)$ is nonempty. -/
theorem palaisSmaleValuesAtInf_motzkinMap_ne_empty : palaisSmaleValuesAtInf motzkinMap ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨_, one_mem_palaisSmaleValuesAtInf_motzkinMap⟩

end MotzkinExample

/-! ### 2. Example 4.2: Proper Polynomial Map Unbounded Below with Bounded Sections -/

section Example42

/-- The polynomial map $f \colon \mathbb{R}^3 \to \mathbb{R}^2$ defined by
$f(x_1, x_2, x_3) = (x_1^2 + x_2^2 + x_3^2, x_3^3)$. -/
noncomputable def example42Map (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2, x 2 ^ 3]

theorem example42Map_def (x : EuclideanSpace ℝ (Fin 3)) :
    example42Map x = WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2, x 2 ^ 3] := rfl

@[simp, grind =]
theorem example42Map_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    example42Map x 0 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := rfl

@[simp, grind =]
theorem example42Map_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    example42Map x 1 = x 2 ^ 3 := rfl

/-- `example42Map` is a polynomial map $\mathbb{R}^3 \to \mathbb{R}^2$. -/
theorem isPolynomialMap_example42Map : IsPolynomialMap example42Map :=
  ⟨![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2, X 2 ^ 3], fun x i ↦ by fin_cases i <;> simp [example42Map]⟩

private lemma example42Map_zero_eq_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    example42Map x 0 = ‖x‖ ^ 2 := by
  rw [example42Map_apply_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- `example42Map` is a proper map $\mathbb{R}^3 \to \mathbb{R}^2$. -/
theorem isProperMap_example42Map : IsProperMap example42Map := by
  intro tbar A hA_sub hA_comp
  refine Metric.isCompact_of_isClosed_isBounded
    (hA_comp.isClosed.preimage isPolynomialMap_example42Map.continuous)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max (tbar 0) 0 + 1, fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : ‖x‖ ^ 2 ≤ max (tbar 0) 0 := by
    rw [← example42Map_zero_eq_norm_sq]
    exact ((hA_sub hx).2 0).trans (le_max_left _ _)
  nlinarith [norm_nonneg x, le_max_right (tbar 0) 0]

/-- Every section $[f(\mathbb{R}^3)]_t$ of `example42Map` is bounded. -/
theorem isBoundedSection_range_example42Map (t : EuclideanSpace ℝ (Fin 2)) :
    IsBoundedSection (Set.range example42Map) t := by
  rw [isBoundedSection_iff_euclidLE]
  let B : ℝ := max (t 0) 0 + 1
  refine ⟨WithLp.toLp 2 ![0, -B ^ 3], ?_⟩
  rintro _ ⟨⟨x, rfl⟩, hle⟩ i
  fin_cases i
  · change 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2; positivity
  · change -B ^ 3 ≤ x 2 ^ 3
    have hx2_sq : x 2 ^ 2 ≤ max (t 0) 0 := by
      have h0 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ t 0 := hle 0
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), le_max_left (t 0) 0]
    have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_right (t 0) 0]
    have hx2_ge : -B ≤ x 2 := by
      dsimp [B]; nlinarith [le_max_right (t 0) 0]
    have hcube : x 2 ^ 3 + B ^ 3 = (x 2 + B) * ((x 2 - B / 2) ^ 2 + 3 * B ^ 2 / 4) := by ring
    have hfac_nn : 0 ≤ (x 2 - B / 2) ^ 2 + 3 * B ^ 2 / 4 := by positivity
    have hsum_nn : 0 ≤ x 2 ^ 3 + B ^ 3 := by
      rw [hcube]; exact mul_nonneg (by linarith) hfac_nn
    linarith

/-- `example42Map` is not bounded from below with respect to $\mathbb{R}^2_+$. -/
theorem not_exists_lower_bound_example42Map :
    ¬ ∃ a : EuclideanSpace ℝ (Fin 2), ∀ x, euclidLE a (example42Map x) := by
  rintro ⟨a, ha⟩
  let r : ℝ := min (a 1 - 1) (-1)
  have hr_le1 : r ≤ a 1 - 1 := min_le_left _ _
  have hr_le_neg1 : r ≤ -1 := min_le_right _ _
  have h1 := ha (WithLp.toLp 2 ![0, 0, r]) 1
  change a 1 ≤ r ^ 3 at h1
  have hr_cube_le : r ^ 3 ≤ r := by
    have hid : r - r ^ 3 = (-r) * (r ^ 2 - 1) := by ring
    have hsq_ge : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Exact Pareto solution set of `example42Map`:
$\mathrm{sol}(\mathrm{VP}) = \{x \in \mathbb{R}^3 \mid x_1 = 0 \wedge x_2 = 0 \wedge x_3 \le 0\}$.
-/
theorem paretoSolutions_example42Map :
    paretoSolutions example42Map = {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ≤ 0} := by
  ext x
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
  have hcl : example42Map x ∈ _root_.closure (Set.range example42Map) := subset_closure ⟨x, rfl⟩
  simp only [hcl, true_and, mem_ofPred_eq]
  constructor
  · intro hpar
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -|x 2|]
    have hle : euclidLE (example42Map y) (example42Map x) := by
      intro i; fin_cases i
      · change 0 ^ 2 + 0 ^ 2 + (-|x 2|) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
        rw [neg_sq, sq_abs]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      · change (-|x 2|) ^ 3 ≤ x 2 ^ 3
        rcases le_total 0 (x 2) with hx2 | hx2
        · rw [abs_of_nonneg hx2]; nlinarith [sq_nonneg (x 2)]
        · rw [abs_of_nonpos hx2, neg_neg]
    have heq := hpar y hle
    have heq0 : (0 : ℝ) ^ 2 + 0 ^ 2 + (-|x 2|) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
      congrArg (fun v ↦ v 0) heq
    rw [neg_sq, sq_abs] at heq0
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have heq1 : (-|x 2|) ^ 3 = x 2 ^ 3 := congrArg (fun v ↦ v 1) heq
    have hx2 : x 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      rw [abs_of_pos hpos] at heq1
      have hpow : 0 < x 2 ^ 3 := pow_pos hpos 3
      linarith [show (-x 2) ^ 3 = -(x 2 ^ 3) by ring]
    exact ⟨hx0, hx1, hx2⟩
  · rintro ⟨hx0, hx1, hx2⟩ y hle
    have hle0 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ x 2 ^ 2 := by
      have h := hle 0; dsimp at h; linarith [show x 0 ^ 2 = 0 by simp [hx0],
        show x 1 ^ 2 = 0 by simp [hx1]]
    have hle1 : y 2 ^ 3 ≤ x 2 ^ 3 := hle 1
    have hy2_le_x2 : y 2 ≤ x 2 := by
      by_contra hgt; push Not at hgt
      have hdiff : y 2 ^ 3 - x 2 ^ 3 =
          (y 2 - x 2) * ((y 2 + x 2 / 2) ^ 2 + 3 * x 2 ^ 2 / 4) := by ring
      have hfac_pos : 0 < (y 2 + x 2 / 2) ^ 2 + 3 * x 2 ^ 2 / 4 := by
        by_cases hx20 : x 2 = 0
        · rw [hx20] at hgt ⊢; simp [sq_pos_of_pos hgt]
        · linarith [sq_nonneg (y 2 + x 2 / 2), sq_pos_of_ne_zero hx20]
      have hcube_gt : 0 < y 2 ^ 3 - x 2 ^ 3 := by
        rw [hdiff]; exact mul_pos (sub_pos.mpr hgt) hfac_pos
      linarith
    have hx2_sq_le : x 2 ^ 2 ≤ y 2 ^ 2 := by nlinarith
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy2_eq : y 2 = x 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    ext i; fin_cases i
    · simp [hx0, hx1, hy0, hy1, hy2_eq]
    · simp [hy2_eq]

/-- `example42Map` admits at least one Pareto solution. -/
theorem nonempty_paretoSolutions_example42Map : (paretoSolutions example42Map).Nonempty := by
  rw [paretoSolutions_example42Map]
  exact ⟨0, by simp⟩

end Example42

/-! ### 3. Example 4.3: Motzkin Epigraph Lift and Sharp Section-Boundedness Characterization -/

section Example43

/-- The polynomial map $f \colon \mathbb{R}^3 \to \mathbb{R}^3$ defined by
$f(x_1, x_2, x_3) = (x_1, x_2, M(x_1, x_2) + x_3^2)$. -/
noncomputable def example43Map (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2]

theorem example43Map_def (x : EuclideanSpace ℝ (Fin 3)) :
    example43Map x =
      WithLp.toLp 2 ![x 0, x 1, motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2] := rfl

@[simp, grind =]
theorem example43Map_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : example43Map x 0 = x 0 := rfl

@[simp, grind =]
theorem example43Map_apply_one (x : EuclideanSpace ℝ (Fin 3)) : example43Map x 1 = x 1 := rfl

@[simp, grind =]
theorem example43Map_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    example43Map x 2 = motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2 := rfl

/-- `example43Map` is a polynomial map $\mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem isPolynomialMap_example43Map : IsPolynomialMap example43Map :=
  ⟨![X 0, X 1, X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 2 - C 3 * X 0 ^ 2 * X 1 ^ 2 + 1 + X 2 ^ 2],
   fun x i ↦ by fin_cases i <;> simp [example43Map]⟩

/-- Epigraph image representation
$f(\mathbb{R}^3) = \{t \in \mathbb{R}^3 \mid M(t_1, t_2) \le t_3\}$. -/
theorem range_example43Map :
    Set.range example43Map =
      {t : EuclideanSpace ℝ (Fin 3) | motzkinMap (WithLp.toLp 2 ![t 0, t 1]) 0 ≤ t 2} := by
  ext t
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    change motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 ≤
      motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2
    linarith [sq_nonneg (x 2)]
  · intro hle
    refine ⟨WithLp.toLp 2 ![t 0, t 1, √(t 2 - motzkinMap (WithLp.toLp 2 ![t 0, t 1]) 0)], ?_⟩
    ext i; fin_cases i
    · rfl
    · rfl
    · change motzkinMap (WithLp.toLp 2 ![t 0, t 1]) 0 +
        √(t 2 - motzkinMap (WithLp.toLp 2 ![t 0, t 1]) 0) ^ 2 = t 2
      rw [Real.sq_sqrt (sub_nonneg.mpr hle)]; ring

/-- Exact characterization of bounded sections $[f(\mathbb{R}^3)]_t$ for `example43Map`:
$[f(\mathbb{R}^3)]_t$ is bounded if and only if $t_3 < 1$ or $(t_1 < 0 \wedge t_2 < 0)$. -/
theorem isBoundedSection_range_example43Map_iff (t : EuclideanSpace ℝ (Fin 3)) :
    IsBoundedSection (Set.range example43Map) t ↔ t 2 < 1 ∨ (t 0 < 0 ∧ t 1 < 0) := by
  rw [isBoundedSection_iff_euclidLE]
  constructor
  · intro ⟨a, ha⟩
    by_contra hnot; push Not at hnot
    obtain ⟨ht2, ht01⟩ := hnot
    by_cases ht0 : 0 ≤ t 0
    · let c : ℝ := min (t 1) (a 1 - 1)
      let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, c, 0]
      have hx_sec : example43Map x ∈ sectionAt (Set.range example43Map) t := by
        refine ⟨⟨x, rfl⟩, fun i ↦ ?_⟩
        fin_cases i
        · exact ht0
        · exact min_le_left _ _
        · change motzkinMap (WithLp.toLp 2 ![0, c]) 0 + 0 ^ 2 ≤ t 2
          simpa using ht2
      have ha1 : a 1 ≤ c := ha (example43Map x) hx_sec 1
      linarith [min_le_right (t 1) (a 1 - 1)]
    · push Not at ht0
      have ht1 : 0 ≤ t 1 := ht01 ht0
      let c : ℝ := min (t 0) (a 0 - 1)
      let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, 0, 0]
      have hx_sec : example43Map x ∈ sectionAt (Set.range example43Map) t := by
        refine ⟨⟨x, rfl⟩, fun i ↦ ?_⟩
        fin_cases i
        · exact min_le_left _ _
        · exact ht1
        · change motzkinMap (WithLp.toLp 2 ![c, 0]) 0 + 0 ^ 2 ≤ t 2
          simpa using ht2
      have ha0 : a 0 ≤ c := ha (example43Map x) hx_sec 0
      linarith [min_le_right (t 0) (a 0 - 1)]
  · rintro (ht2 | ⟨ht0, ht1⟩)
    · refine ⟨WithLp.toLp 2 ![-2, -2, 0], fun y hy i ↦ ?_⟩
      obtain ⟨hy_range, hy_le⟩ := hy
      rw [range_example43Map] at hy_range
      have hM_lt : motzkinMap (WithLp.toLp 2 ![y 0, y 1]) 0 < 1 :=
        (hy_range.trans (hy_le 2)).trans_lt ht2
      have hnorm : ‖(WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 :=
        norm_le_two_of_motzkinMap_lt_one hM_lt
      fin_cases i
      · have habs : |y 0| ≤ 2 :=
          (abs_apply_le_norm (WithLp.toLp 2 ![y 0, y 1]) 0).trans hnorm
        change -2 ≤ y 0; linarith [neg_abs_le (y 0)]
      · have habs : |y 1| ≤ 2 :=
          (abs_apply_le_norm (WithLp.toLp 2 ![y 0, y 1]) 1).trans hnorm
        change -2 ≤ y 1; linarith [neg_abs_le (y 1)]
      · change 0 ≤ y 2
        exact (motzkinMap_nonneg (WithLp.toLp 2 ![y 0, y 1])).trans hy_range
    · let P : ℝ := (t 0) ^ 2 * (t 1) ^ 2
      have hP_pos : 0 < P := mul_pos (sq_pos_of_neg ht0) (sq_pos_of_neg ht1)
      let B : ℝ := max 0 (t 2 - 1) / P + 3
      have hB_pos : 0 < B := by dsimp [B]; positivity
      refine ⟨WithLp.toLp 2 ![-(B + 1), -(B + 1), 0], fun y hy i ↦ ?_⟩
      obtain ⟨hy_range, hy_le⟩ := hy
      rw [range_example43Map] at hy_range
      have hyM_le : motzkinMap (WithLp.toLp 2 ![y 0, y 1]) 0 ≤ y 2 := hy_range
      have hy2_le : y 2 ≤ t 2 := hy_le 2
      have hy0_sq : (t 0) ^ 2 ≤ (y 0) ^ 2 := by nlinarith [hy_le 0]
      have hy1_sq : (t 1) ^ 2 ≤ (y 1) ^ 2 := by nlinarith [hy_le 1]
      have hP_le : P ≤ (y 0) ^ 2 * (y 1) ^ 2 :=
        mul_le_mul hy0_sq hy1_sq (sq_nonneg _) (sq_nonneg _)
      have hsum_le_B : (y 0) ^ 2 + (y 1) ^ 2 ≤ B := by
        by_cases hle3 : (y 0) ^ 2 + (y 1) ^ 2 ≤ 3
        · dsimp [B]; linarith [show 0 ≤ max 0 (t 2 - 1) / P by positivity]
        · push Not at hle3
          have hsub := motzkinMap_sub_one (WithLp.toLp 2 ![y 0, y 1])
          change motzkinMap (WithLp.toLp 2 ![y 0, y 1]) 0 - 1 =
            (y 0) ^ 2 * (y 1) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2 - 3) at hsub
          have hprod_le : P * ((y 0) ^ 2 + (y 1) ^ 2 - 3) ≤ max 0 (t 2 - 1) := by
            calc P * ((y 0) ^ 2 + (y 1) ^ 2 - 3)
                ≤ (y 0) ^ 2 * (y 1) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2 - 3) :=
                  mul_le_mul_of_nonneg_right hP_le (by linarith)
              _ = motzkinMap (WithLp.toLp 2 ![y 0, y 1]) 0 - 1 := hsub.symm
              _ ≤ t 2 - 1 := by linarith
              _ ≤ max 0 (t 2 - 1) := le_max_right _ _
          have hdiv : (y 0) ^ 2 + (y 1) ^ 2 - 3 ≤ max 0 (t 2 - 1) / P :=
            (le_div_iff₀ hP_pos).mpr (by linarith)
          dsimp [B]; linarith
      fin_cases i
      · change -(B + 1) ≤ y 0
        nlinarith [sq_nonneg (y 1)]
      · change -(B + 1) ≤ y 1
        nlinarith [sq_nonneg (y 0)]
      · change 0 ≤ y 2
        exact (motzkinMap_nonneg (WithLp.toLp 2 ![y 0, y 1])).trans hyM_le

/-- Sharp characterization of unbounded sections $[f(\mathbb{R}^3)]_t$ for `example43Map`:
$[f(\mathbb{R}^3)]_t$ is unbounded if and only if $t_3 \ge 1$ and $(t_1 \ge 0 \vee t_2 \ge 0)$. -/
theorem not_isBoundedSection_range_example43Map_iff (t : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsBoundedSection (Set.range example43Map) t ↔ 1 ≤ t 2 ∧ (0 ≤ t 0 ∨ 0 ≤ t 1) := by
  rw [isBoundedSection_range_example43Map_iff]
  push Not
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ht0 ↦ h.resolve_left ht0.not_ge⟩
  by_cases ht0 : 0 ≤ t 0
  · exact Or.inl ht0
  · exact Or.inr (h (lt_of_not_ge ht0))

/-- Counterexample showing that $t_3 \ge 1$ alone does not make $[f(\mathbb{R}^3)]_t$ unbounded:
at $t = (-2, -2, 81) \in f(\mathbb{R}^3)$, $t_3 = 81 \ge 1$ while $[f(\mathbb{R}^3)]_t$ is
bounded. -/
theorem example43_bounded_section_ge_one_counterexample :
    WithLp.toLp 2 ![-2, -2, 81] ∈ Set.range example43Map ∧
      (1 : ℝ) ≤ (WithLp.toLp 2 ![-2, -2, 81] : EuclideanSpace ℝ (Fin 3)) 2 ∧
      IsBoundedSection (Set.range example43Map) (WithLp.toLp 2 ![-2, -2, 81]) := by
  refine ⟨⟨WithLp.toLp 2 ![-2, -2, 0], ?_⟩, by norm_num, ?_⟩
  · ext i; fin_cases i <;> norm_num [example43Map]
  · rw [isBoundedSection_range_example43Map_iff]
    exact Or.inr ⟨by norm_num, by norm_num⟩

/-- The point $\bar t = (1, 1, 0)$ belongs to the image $f(\mathbb{R}^3)$ of `example43Map`. -/
theorem mem_range_example43Map_one_one_zero :
    WithLp.toLp 2 ![1, 1, 0] ∈ Set.range example43Map :=
  ⟨WithLp.toLp 2 ![1, 1, 0], by ext i; fin_cases i <;> norm_num [example43Map]⟩

/-- The section $[f(\mathbb{R}^3)]_{(1, 1, 0)}$ of `example43Map` is bounded. -/
theorem isBoundedSection_range_example43Map_one_one_zero :
    IsBoundedSection (Set.range example43Map) (WithLp.toLp 2 ![1, 1, 0]) := by
  rw [isBoundedSection_range_example43Map_iff]
  exact Or.inl zero_lt_one

/-- `example43Map` is proper at sublevel $\bar t = (1, 1, 0)$. -/
theorem isProperAtSublevel_example43Map_one_one_zero :
    IsProperAtSublevel example43Map (WithLp.toLp 2 ![1, 1, 0]) := by
  intro A hA_sub hA_comp
  refine Metric.isCompact_of_isClosed_isBounded
    (hA_comp.isClosed.preimage isPolynomialMap_example43Map.continuous)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle2 : motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2 ≤ 0 := (hA_sub hx).2 2
  have hM_nn := motzkinMap_nonneg (WithLp.toLp 2 ![x 0, x 1])
  have hM_zero : motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 = 0 :=
    le_antisymm (by linarith [sq_nonneg (x 2)]) hM_nn
  have hx2_zero : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (x 2)))
  obtain ⟨h0_abs, h1_abs⟩ := (motzkinMap_eq_zero_iff (WithLp.toLp 2 ![x 0, x 1])).mp hM_zero
  change |x 0| = 1 at h0_abs
  change |x 1| = 1 at h1_abs
  have hnorm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (x 0), ← sq_abs (x 1),
      h0_abs, h1_abs, hx2_zero]
    norm_num
  nlinarith [norm_nonneg x]

/-- The point $(-1, -1, 0)$ is a Pareto solution of `example43Map`. -/
theorem neg_one_neg_one_zero_mem_paretoSolutions_example43Map :
    WithLp.toLp 2 ![-1, -1, 0] ∈ paretoSolutions example43Map := by
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -1, 0]
  have hfxStar : example43Map xStar = xStar := by
    ext i; fin_cases i <;> norm_num [xStar, example43Map]
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
  refine ⟨subset_closure ⟨xStar, rfl⟩, fun x hle ↦ ?_⟩
  rw [hfxStar] at hle ⊢
  have hx0_le : x 0 ≤ -1 := hle 0
  have hx1_le : x 1 ≤ -1 := hle 1
  have hle2 : motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 + x 2 ^ 2 ≤ 0 := hle 2
  have hM_nn := motzkinMap_nonneg (WithLp.toLp 2 ![x 0, x 1])
  have hM_zero : motzkinMap (WithLp.toLp 2 ![x 0, x 1]) 0 = 0 :=
    le_antisymm (by linarith [sq_nonneg (x 2)]) hM_nn
  have hx2_zero : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (x 2)))
  obtain ⟨h0_abs, h1_abs⟩ := (motzkinMap_eq_zero_iff (WithLp.toLp 2 ![x 0, x 1])).mp hM_zero
  change |x 0| = 1 at h0_abs
  change |x 1| = 1 at h1_abs
  have hx0_eq : x 0 = -1 := by
    rw [abs_of_neg (by linarith)] at h0_abs; linarith
  have hx1_eq : x 1 = -1 := by
    rw [abs_of_neg (by linarith)] at h1_abs; linarith
  ext i; fin_cases i <;> norm_num [xStar, example43Map, hx0_eq, hx1_eq, hx2_zero]

/-- `example43Map` admits at least one Pareto solution. -/
theorem nonempty_paretoSolutions_example43Map : (paretoSolutions example43Map).Nonempty :=
  ⟨WithLp.toLp 2 ![-1, -1, 0], neg_one_neg_one_zero_mem_paretoSolutions_example43Map⟩

/-- `example43Map` is not bounded from below with respect to $\mathbb{R}^3_+$. -/
theorem not_exists_lower_bound_example43Map :
    ¬ ∃ a : EuclideanSpace ℝ (Fin 3), ∀ x, euclidLE a (example43Map x) := by
  rintro ⟨a, ha⟩
  have h0 := ha (WithLp.toLp 2 ![a 0 - 1, 0, 0]) 0
  change a 0 ≤ a 0 - 1 at h0
  linarith

end Example43

end Papers.arxiv_1611_07108
