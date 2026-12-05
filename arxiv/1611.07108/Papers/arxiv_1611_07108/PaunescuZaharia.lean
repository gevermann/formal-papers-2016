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

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_1611_07108.PalaisSmaleProperness

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Păunescu–Zaharia Polynomial Family and Proper-Map Equivalence

Formalizes Remark 3.5(i) and the canonical topological proper-map equivalence for Remark 3.7 under
standard Lean axioms for Do Sang Kim, Tien-Son Pham, and Nguyen Van Tuyen, *On the existence
of Pareto solutions for polynomial vector optimization problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.isProperMap_iff_mathlib_isProperMap`,
  `Papers.arxiv_1611_07108.IsPolynomialMap.isProperMap_iff_mathlib`: equivalence between
  sublevel-wise properness `Papers.arxiv_1611_07108.IsProperMap` and Mathlib's
  `_root_.IsProperMap` on Euclidean spaces.
- `Papers.arxiv_1611_07108.paunescuZahariaPoly`,
  `Papers.arxiv_1611_07108.paunescuZahariaMap`,
  `Papers.arxiv_1611_07108.isPolynomialMap_paunescuZahariaMap`: the Păunescu–Zaharia two-parameter
  polynomial family $f_{d,q}(x_1, x_2, x_3) = x_1 - 3 x_1^{2d+1} x_2^{2q} +
  2 x_1^{3d+1} x_2^{3q} + x_2 x_3$ on $\mathbb{R}^3$.
- `Papers.arxiv_1611_07108.tangencyValuesAtInf_paunescuZahariaMap`: $T_\infty(f_{d,q}) =
  \emptyset$ for all $d, q \ge 1$.
- `Papers.arxiv_1611_07108.weakPalaisSmaleValuesAtInf_paunescuZahariaMap_eq_empty_iff`,
  `Papers.arxiv_1611_07108.weakPalaisSmaleValuesAtInf_paunescuZahariaMap_nonempty_iff`:
  $K_\infty(f_{d,q}) = \emptyset \iff d \le q$, and $K_\infty(f_{d,q}) \ne \emptyset \iff q < d$.
- `tangencyValuesAtInf_ssubset_weakPalaisSmaleValuesAtInf_paunescuZahariaMap`:
  strict inclusion $T_\infty(f_{d,q}) \subsetneq K_\infty(f_{d,q})$ whenever $1 \le q < d$.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`:
- Remark 3.5(i) (lines 485–488): strictness of $T_\infty(f) \subseteq K_\infty(f)$ on the
  Păunescu–Zaharia polynomial class $f_{nq}$.
- Definition 3.4(ii) and Remark 3.7 (lines 533–539): topological properness of continuous and
  polynomial maps $\mathbb{R}^n \to \mathbb{R}^m$.
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

/-! ### 1. Equivalence with Mathlib `_root_.IsProperMap` -/

section ProperMapBridge

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- On Euclidean spaces, continuity together with `Papers.arxiv_1611_07108.IsProperMap` is
equivalent to Mathlib's topological `_root_.IsProperMap`. -/
theorem isProperMap_iff_mathlib_isProperMap :
    Continuous f ∧ IsProperMap f ↔ _root_.IsProperMap f := by
  rw [isProperMap_iff_forall_isCompact_preimage, _root_.isProperMap_iff_isCompact_preimage]

/-- For polynomial maps $f \colon \mathbb{R}^n \to \mathbb{R}^m$, `IsProperMap f` is equivalent to
Mathlib's `_root_.IsProperMap f`. -/
theorem IsPolynomialMap.isProperMap_iff_mathlib (hf : IsPolynomialMap f) :
    IsProperMap f ↔ _root_.IsProperMap f :=
  (and_iff_right hf.continuous).symm.trans isProperMap_iff_mathlib_isProperMap

end ProperMapBridge

/-! ### 2. Remark 3.5(i): Păunescu–Zaharia Polynomial Family -/

section PaunescuZaharia

private noncomputable def coordCLM (k : ℕ) (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).toContinuousLinearMap

private lemma abs_apply_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, abs_nonneg (v i), sq_abs (v i)]

private lemma tendsto_apply_of_tendsto {k : ℕ} {α : Type*} {l : Filter α}
    {u : α → EuclideanSpace ℝ (Fin k)} {t : EuclideanSpace ℝ (Fin k)}
    (h : Tendsto u l (𝓝 t)) (i : Fin k) : Tendsto (fun a ↦ u a i) l (𝓝 (t i)) :=
  ((coordCLM k i).continuous.tendsto t).comp h

private lemma tendsto_zero_of_abs_tendsto_zero {u : ℕ → ℝ}
    (h : Tendsto (fun k ↦ |u k|) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h)

private lemma tendsto_abs_atTop_or_exists_subseq_tendsto (u : ℕ → ℝ) :
    Tendsto (fun k ↦ |u k|) atTop atTop ∨
      ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 L) := by
  by_cases h : Tendsto (fun k ↦ |u k|) atTop atTop
  · exact Or.inl h
  · right
    rw [Filter.tendsto_atTop] at h; push Not at h
    obtain ⟨B, hB⟩ := h
    have hfreq : ∃ᶠ k in atTop, u k ∈ Metric.closedBall (0 : ℝ) B :=
      hB.mono fun k hk ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hk.le
    obtain ⟨L, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℝ) B).tendsto_subseq' hfreq
    exact ⟨L, φ, hφ, hlim⟩

/-- The Păunescu–Zaharia polynomial
$P_{d,q}(X_0, X_1, X_2) = X_0 - 3 X_0^{2d+1} X_1^{2q} + 2 X_0^{3d+1} X_1^{3q} + X_1 X_2$
in three variables. -/
noncomputable def paunescuZahariaPoly (d q : ℕ) : MvPolynomial (Fin 3) ℝ :=
  X 0 - 3 * X 0 ^ (2 * d + 1) * X 1 ^ (2 * q) + 2 * X 0 ^ (3 * d + 1) * X 1 ^ (3 * q) + X 1 * X 2

theorem paunescuZahariaPoly_def (d q : ℕ) :
    paunescuZahariaPoly d q =
      X 0 - 3 * X 0 ^ (2 * d + 1) * X 1 ^ (2 * q) + 2 * X 0 ^ (3 * d + 1) * X 1 ^ (3 * q) +
        X 1 * X 2 := rfl

/-- The Păunescu–Zaharia polynomial map $f_{d,q} \colon \mathbb{R}^3 \to \mathbb{R}^1$ given by
$f_{d,q}(x_1, x_2, x_3) = x_1 - 3 x_1^{2d+1} x_2^{2q} + 2 x_1^{3d+1} x_2^{3q} + x_2 x_3$. -/
noncomputable def paunescuZahariaMap (d q : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 1) :=
  polyEvalMap ![paunescuZahariaPoly d q] x

theorem paunescuZahariaMap_def (d q : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    paunescuZahariaMap d q x = polyEvalMap ![paunescuZahariaPoly d q] x := rfl

@[simp, grind =]
theorem paunescuZahariaMap_apply (d q : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    paunescuZahariaMap d q x 0 =
      x 0 - 3 * x 0 ^ (2 * d + 1) * x 1 ^ (2 * q) + 2 * x 0 ^ (3 * d + 1) * x 1 ^ (3 * q) +
        x 1 * x 2 := by
  simp [paunescuZahariaMap, paunescuZahariaPoly]

/-- For all $d, q \in \mathbb{N}$, `paunescuZahariaMap d q` is a polynomial map
$\mathbb{R}^3 \to \mathbb{R}^1$. -/
theorem isPolynomialMap_paunescuZahariaMap (d q : ℕ) :
    IsPolynomialMap (paunescuZahariaMap d q) :=
  isPolynomialMap_polyEvalMap ![paunescuZahariaPoly d q]

private def pzAuxPoly (d : ℕ) (z : ℝ) : ℝ :=
  (z - 1) * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1)

private lemma paunescuZahariaMap_apply_factored (d q : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    paunescuZahariaMap d q x 0 =
      x 0 * (x 0 ^ d * x 1 ^ q - 1) ^ 2 * (2 * (x 0 ^ d * x 1 ^ q) + 1) + x 1 * x 2 := by
  rw [paunescuZahariaMap_apply]
  have h2d : x 0 ^ (2 * d + 1) = x 0 * (x 0 ^ d) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 d, pow_mul, mul_comm]
  have h3d : x 0 ^ (3 * d + 1) = x 0 * (x 0 ^ d) ^ 3 := by
    rw [pow_add, pow_one, mul_comm 3 d, pow_mul, mul_comm]
  have h2q : x 1 ^ (2 * q) = (x 1 ^ q) ^ 2 := by rw [mul_comm 2 q, pow_mul]
  have h3q : x 1 ^ (3 * q) = (x 1 ^ q) ^ 3 := by rw [mul_comm 3 q, pow_mul]
  rw [h2d, h3d, h2q, h3q]
  ring

private lemma gradient_paunescuZahariaMap {d q : ℕ} (hq : 1 ≤ q) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ paunescuZahariaMap d q y 0) x =
      WithLp.toLp 2 ![pzAuxPoly d (x 0 ^ d * x 1 ^ q),
        6 * (q : ℝ) * x 0 ^ (2 * d + 1) * x 1 ^ (2 * q - 1) * (x 0 ^ d * x 1 ^ q - 1) + x 2,
        x 1] := by
  have hp : paunescuZahariaPoly d q =
      X 0 - C 3 * X 0 ^ (2 * d + 1) * X 1 ^ (2 * q) +
        C 2 * X 0 ^ (3 * d + 1) * X 1 ^ (3 * q) + X 1 * X 2 := by
    rw [paunescuZahariaPoly_def, ← map_ofNat C 3, ← map_ofNat C 2]
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ paunescuZahariaMap d q y 0) =
      fun y ↦ MvPolynomial.eval y.ofLp (paunescuZahariaPoly d q) := by
    ext y; simp [paunescuZahariaMap]
  rw [heq, gradient_mvPolynomial_eval, hp]
  ext j; fin_cases j
  · suffices 1 - x.ofLp 1 ^ (2 * q) * (3 * ((2 * (d : ℝ) + 1) * x.ofLp 0 ^ (2 * d))) +
        x.ofLp 1 ^ (3 * q) * (2 * ((3 * (d : ℝ) + 1) * x.ofLp 0 ^ (3 * d))) =
        (x.ofLp 0 ^ d * x.ofLp 1 ^ q - 1) *
          ((6 * (d : ℝ) + 2) * (x.ofLp 0 ^ d * x.ofLp 1 ^ q) ^ 2 -
            x.ofLp 0 ^ d * x.ofLp 1 ^ q - 1) by
      simpa [pzAuxPoly] using this
    have h2d : x.ofLp 0 ^ (2 * d) = (x.ofLp 0 ^ d) ^ 2 := by rw [mul_comm 2 d, pow_mul]
    have h3d : x.ofLp 0 ^ (3 * d) = (x.ofLp 0 ^ d) ^ 3 := by rw [mul_comm 3 d, pow_mul]
    have h2q : x.ofLp 1 ^ (2 * q) = (x.ofLp 1 ^ q) ^ 2 := by rw [mul_comm 2 q, pow_mul]
    have h3q : x.ofLp 1 ^ (3 * q) = (x.ofLp 1 ^ q) ^ 3 := by rw [mul_comm 3 q, pow_mul]
    rw [h2d, h3d, h2q, h3q]; ring
  · suffices -(3 * x.ofLp 0 ^ (2 * d + 1) * (2 * (q : ℝ) * x.ofLp 1 ^ (2 * q - 1))) +
        2 * x.ofLp 0 ^ (3 * d + 1) * (3 * (q : ℝ) * x.ofLp 1 ^ (3 * q - 1)) =
        6 * (q : ℝ) * x.ofLp 0 ^ (2 * d + 1) * x.ofLp 1 ^ (2 * q - 1) *
          (x.ofLp 0 ^ d * x.ofLp 1 ^ q - 1) by
      simpa using this
    have h2d : x.ofLp 0 ^ (3 * d + 1) = x.ofLp 0 ^ (2 * d + 1) * x.ofLp 0 ^ d := by
      rw [← pow_add]; congr 1; omega
    have h3q : x.ofLp 1 ^ (3 * q - 1) = x.ofLp 1 ^ (2 * q - 1) * x.ofLp 1 ^ q := by
      rw [← pow_add]; congr 1; omega
    rw [h2d, h3q]; ring
  · simp

private lemma exists_gradient_eq_smul_of_mem_tangencyVariety_dim_one {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ tangencyVariety f) (hx_ne : x ≠ 0) :
    ∃ c : ℝ, gradient (fun y ↦ f y 0) x = c • x := by
  obtain ⟨lam, μ, hne, hsum⟩ := mem_tangencyVariety_iff.mp hx
  rw [Fin.sum_univ_one] at hsum
  have hlam0 : lam 0 ≠ 0 := by
    intro h0
    have hlam : lam = 0 := by ext i; fin_cases i; exact h0
    rcases hne with h | hμ
    · exact h hlam
    · rw [h0, zero_smul, zero_add] at hsum
      exact hx_ne ((smul_eq_zero.mp hsum).resolve_left hμ)
  refine ⟨-μ / lam 0, ?_⟩
  have h1 : lam 0 • gradient (fun y ↦ f y 0) x = (-μ) • x :=
    (eq_neg_of_add_eq_zero_left hsum).trans (neg_smul μ x).symm
  calc gradient (fun y ↦ f y 0) x
      = (lam 0)⁻¹ • (lam 0 • gradient (fun y ↦ f y 0) x) := by rw [inv_smul_smul₀ hlam0]
    _ = (lam 0)⁻¹ • ((-μ) • x) := by rw [h1]
    _ = (-μ / lam 0) • x := by rw [smul_smul, div_eq_inv_mul, mul_comm]

private lemma tangency_relations_paunescuZaharia {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ tangencyVariety (paunescuZahariaMap d q))
    (hx_ne : x ≠ 0) :
    (x 1 = 0 ∧ |paunescuZahariaMap d q x 0| = ‖x‖) ∨
      (x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ^ d * x 1 ^ q ≠ 1 ∧ pzAuxPoly d (x 0 ^ d * x 1 ^ q) ≠ 0 ∧
        x 2 = x 0 * x 1 / pzAuxPoly d (x 0 ^ d * x 1 ^ q) ∧
        x 1 ^ 2 * (pzAuxPoly d (x 0 ^ d * x 1 ^ q) ^ 2 - x 0 ^ 2) =
          6 * (q : ℝ) * x 0 ^ 2 * (x 0 ^ d * x 1 ^ q) ^ 2 * (x 0 ^ d * x 1 ^ q - 1) *
            pzAuxPoly d (x 0 ^ d * x 1 ^ q)) := by
  obtain ⟨c, hc⟩ := exists_gradient_eq_smul_of_mem_tangencyVariety_dim_one hx hx_ne
  rw [gradient_paunescuZahariaMap hq x] at hc
  have hc0 : pzAuxPoly d (x 0 ^ d * x 1 ^ q) = c * x 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have hc1 : 6 * (q : ℝ) * x 0 ^ (2 * d + 1) * x 1 ^ (2 * q - 1) *
      (x 0 ^ d * x 1 ^ q - 1) + x 2 = c * x 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have hc2 : x 1 = c * x 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  by_cases hx1 : x 1 = 0
  · left
    refine ⟨hx1, ?_⟩
    have hz : x 0 ^ d * x 1 ^ q = 0 := by rw [hx1, zero_pow (by omega), mul_zero]
    have hQ0 : pzAuxPoly d 0 = 1 := by simp [pzAuxPoly]
    rw [hz, hQ0] at hc0
    have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc0
    have hx2 : x 2 = 0 := by
      rw [hx1] at hc2
      exact (mul_eq_zero.mp hc2.symm).resolve_left hc_ne
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hx1, hx2]
      simp [Real.sqrt_sq_eq_abs]
    have hval : paunescuZahariaMap d q x 0 = x 0 := by
      rw [paunescuZahariaMap_apply_factored, hz, hx1]; ring
    rw [hval, hnorm]
  · right
    let z : ℝ := x 0 ^ d * x 1 ^ q
    let Q : ℝ := pzAuxPoly d z
    have hc_ne : c ≠ 0 := fun h ↦ hx1 (by rw [h, zero_mul] at hc2; exact hc2)
    have hx0 : x 0 ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by dsimp [z]; rw [h0, zero_pow (by omega), zero_mul]
      have hQ0 : Q = 1 := by dsimp [Q]; rw [hz0]; simp [pzAuxPoly]
      change Q = c * x 0 at hc0
      rw [hQ0, h0, mul_zero] at hc0; norm_num at hc0
    have hQ_ne : Q ≠ 0 := by change pzAuxPoly d z ≠ 0; rw [hc0]; exact mul_ne_zero hc_ne hx0
    have hz_ne1 : z ≠ 1 := fun h1 ↦ hQ_ne (by dsimp [Q, pzAuxPoly]; rw [h1]; ring)
    have hc_eq : c = Q / x 0 := by change c = pzAuxPoly d z / x 0; rw [hc0]; field_simp [hx0]
    have hx2_eq : x 2 = x 0 * x 1 / Q := by
      rw [hc_eq] at hc2
      field_simp [hx0, hQ_ne] at hc2 ⊢
      linarith
    have hc1_mul : 6 * (q : ℝ) * x 0 * z ^ 2 * (z - 1) + x 1 * x 2 = c * x 1 ^ 2 := by
      have hexp : x 0 ^ (2 * d + 1) * (x 1 ^ (2 * q - 1) * x 1) = x 0 * z ^ 2 := by
        have hq' : x 1 ^ (2 * q - 1) * x 1 = x 1 ^ (2 * q) := by
          rw [← pow_succ]; congr 1; omega
        have hd' : x 0 ^ (2 * d + 1) = x 0 * (x 0 ^ d) ^ 2 := by
          rw [pow_add, pow_one, mul_comm 2 d, pow_mul, mul_comm]
        have hq2 : x 1 ^ (2 * q) = (x 1 ^ q) ^ 2 := by rw [mul_comm 2 q, pow_mul]
        rw [hq', hd', hq2]; dsimp [z]; ring
      have hm := congrArg (fun u ↦ u * x 1) hc1
      dsimp only at hm
      calc 6 * (q : ℝ) * x 0 * z ^ 2 * (z - 1) + x 1 * x 2
          = 6 * (q : ℝ) * (x 0 * z ^ 2) * (z - 1) + x 1 * x 2 := by ring
        _ = 6 * (q : ℝ) * (x 0 ^ (2 * d + 1) * (x 1 ^ (2 * q - 1) * x 1)) * (z - 1) +
              x 1 * x 2 := by rw [hexp]
        _ = (6 * (q : ℝ) * x 0 ^ (2 * d + 1) * x 1 ^ (2 * q - 1) * (z - 1) + x 2) * x 1 := by ring
        _ = c * x 1 * x 1 := hm
        _ = c * x 1 ^ 2 := by ring
    refine ⟨hx0, hx1, hz_ne1, hQ_ne, hx2_eq, ?_⟩
    change x 1 ^ 2 * (Q ^ 2 - x 0 ^ 2) = 6 * (q : ℝ) * x 0 ^ 2 * z ^ 2 * (z - 1) * Q
    rw [hc_eq, hx2_eq] at hc1_mul
    field_simp [hx0, hQ_ne] at hc1_mul
    linarith

private lemma pz_large_z_algebra {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    {x0 x1 x2 z f0 : ℝ} (hx0 : x0 ≠ 0)
    (hz_def : x0 ^ d * x1 ^ q = z) (hz_ge2 : 2 ≤ |z|)
    (hf0 : f0 = x0 * (z - 1) ^ 2 * (2 * z + 1) + x1 * x2)
    (hx2_eq : x2 = x0 * x1 / pzAuxPoly d z)
    (hrel : x1 ^ 2 * (pzAuxPoly d z ^ 2 - x0 ^ 2) =
      6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * (z - 1) * pzAuxPoly d z) :
    min 1 (7 / (12 * (q : ℝ))) * (|z| - 1) ^ 2 ≤ f0 ^ 2 := by
  have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_cast : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hz_sq_ge4 : 4 ≤ z ^ 2 := by
    have h1 : (2 : ℝ) ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ (by norm_num) hz_ge2 2
    rw [sq_abs] at h1; linarith
  have hquad : 7 * z ^ 2 ≤ (6 * (d : ℝ) + 2) * z ^ 2 - z - 1 := by
    have h6d : 8 * z ^ 2 ≤ (6 * (d : ℝ) + 2) * z ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z)
    rcases le_or_gt 0 z with hz_nn | hz_neg
    · rw [abs_of_nonneg hz_nn] at hz_ge2; nlinarith
    · rw [abs_of_neg hz_neg] at hz_ge2; nlinarith
  have hquad_pos : 0 < (6 * (d : ℝ) + 2) * z ^ 2 - z - 1 := by linarith
  have hzm1_ge : |z| - 1 ≤ |z - 1| := by
    rcases le_or_gt 0 z with hz_nn | hz_neg
    · rw [abs_of_nonneg hz_nn] at hz_ge2 ⊢
      rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_neg hz_neg] at hz_ge2 ⊢
      rw [abs_of_neg (by linarith)]; linarith
  have hzm1_pos : 1 ≤ |z - 1| := by linarith
  have h2z_pos : 0 < (2 * z + 1) * (z - 1) := by
    rcases le_or_gt 0 z with hz_nn | hz_neg
    · rw [abs_of_nonneg hz_nn] at hz_ge2; nlinarith
    · rw [abs_of_neg hz_neg] at hz_ge2; nlinarith
  generalize hQ_def : pzAuxPoly d z = Q at hx2_eq hrel
  have hQ_exp : Q = (z - 1) * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1) := hQ_def.symm
  have h2zQ_pos : 0 < (2 * z + 1) * Q := by
    rw [hQ_exp]
    have heq : (2 * z + 1) * ((z - 1) * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1)) =
        ((2 * z + 1) * (z - 1)) * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1) := by ring
    rw [heq]; exact mul_pos h2z_pos hquad_pos
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at h2zQ_pos
  have hQ_abs : |Q| = |z - 1| * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1) := by
    rw [hQ_exp, abs_mul, abs_of_pos hquad_pos]
  have hQ_ge28 : 28 ≤ |Q| := by
    have h28 : (28 : ℝ) ≤ 1 * (7 * 4) := by norm_num
    have hstep1 : (7 : ℝ) * 4 ≤ (6 * (d : ℝ) + 2) * z ^ 2 - z - 1 := by linarith
    rw [hQ_abs]
    exact h28.trans (mul_le_mul hzm1_pos hstep1 (by positivity) (abs_nonneg _))
  have hf_mul : x0 * Q * f0 = x0 ^ 2 * (z - 1) ^ 2 * ((2 * z + 1) * Q) + x0 ^ 2 * x1 ^ 2 := by
    rw [hf0, hx2_eq]; field_simp [hQ_ne]
  have hf_ge : |x0| * (z - 1) ^ 2 * |2 * z + 1| ≤ |f0| := by
    have h1 : x0 ^ 2 * (z - 1) ^ 2 * ((2 * z + 1) * Q) ≤ |x0 * Q * f0| := by
      have hle : x0 ^ 2 * (z - 1) ^ 2 * ((2 * z + 1) * Q) ≤ x0 * Q * f0 := by
        rw [hf_mul]; linarith [mul_nonneg (sq_nonneg x0) (sq_nonneg x1)]
      exact hle.trans (le_abs_self _)
    have h2zQ_abs : (2 * z + 1) * Q = |2 * z + 1| * |Q| := by
      rw [← abs_mul, abs_of_pos h2zQ_pos]
    rw [h2zQ_abs, ← sq_abs x0, abs_mul, abs_mul] at h1
    have hpos : 0 < |x0| * |Q| := mul_pos (abs_pos.mpr hx0) (abs_pos.mpr hQ_ne)
    have h1' : (|x0| * (z - 1) ^ 2 * |2 * z + 1|) * (|x0| * |Q|) ≤ |f0| * (|x0| * |Q|) := by
      linarith
    exact le_of_mul_le_mul_right h1' hpos
  have hx0_sq_ge : min 1 (7 / (12 * (q : ℝ))) ≤ x0 ^ 2 := by
    by_cases hx0_le : |x0| ≤ 1
    · refine (min_le_right _ _).trans ?_
      have hx1_ge1 : 1 ≤ |x1| := by
        by_contra hlt; push Not at hlt
        have hp0 : |x0| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg _) hx0_le
        have hp1 : |x1| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) hlt.le
        have hz_le1 : |z| ≤ 1 := by
          rw [← hz_def, abs_mul, abs_pow, abs_pow]
          exact (mul_le_mul hp0 hp1 (pow_nonneg (abs_nonneg _) q) zero_le_one).trans_eq (mul_one 1)
        linarith
      have hx1_sq : 1 ≤ x1 ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ hx1_ge1
      have hQ_sq_ge : (28 : ℝ) ^ 2 ≤ Q ^ 2 := by
        rw [← sq_abs Q]
        exact pow_le_pow_left₀ (by positivity) hQ_ge28 2
      have hx0_sq_le1 : x0 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) hx0_le
      have hQ_sq_sub : Q ^ 2 / 2 ≤ Q ^ 2 - x0 ^ 2 := by linarith
      have hzmQ : (z - 1) * Q = |z - 1| * |Q| := by
        have hzm1_sq_pos : 0 < (z - 1) ^ 2 := by
          rw [← sq_abs]; exact pow_pos (by linarith) 2
        have hpos : 0 < (z - 1) * Q := by
          rw [hQ_exp]
          have heq : (z - 1) * ((z - 1) * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1)) =
              (z - 1) ^ 2 * ((6 * (d : ℝ) + 2) * z ^ 2 - z - 1) := by ring
          rw [heq]; exact mul_pos hzm1_sq_pos hquad_pos
        rw [← abs_mul, abs_of_pos hpos]
      have hrel' : Q ^ 2 / 2 ≤ 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * |z - 1| * |Q| := by
        have hsub_nn : 0 ≤ Q ^ 2 - x0 ^ 2 := by linarith [sq_nonneg Q]
        have hstep : Q ^ 2 - x0 ^ 2 ≤ x1 ^ 2 * (Q ^ 2 - x0 ^ 2) :=
          le_mul_of_one_le_left hsub_nn hx1_sq
        have hrhs : 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * (z - 1) * Q =
            6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * |z - 1| * |Q| := by
          calc 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * (z - 1) * Q
              = 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * ((z - 1) * Q) := by ring
            _ = 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * |z - 1| * |Q| := by rw [hzmQ]; ring
        linarith [hrel]
      have hQ_pos : 0 < |Q| := by linarith
      have hdiv1 : |Q| / 2 ≤ 6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * |z - 1| := by
        have h1 : (|Q| / 2) * |Q| ≤ (6 * (q : ℝ) * x0 ^ 2 * z ^ 2 * |z - 1|) * |Q| := by
          have hsqQ : Q ^ 2 = |Q| * |Q| := by rw [← sq, sq_abs]
          linarith
        exact le_of_mul_le_mul_right h1 hQ_pos
      have hQ_lb : |z - 1| * (7 * z ^ 2) ≤ |Q| := by
        rw [hQ_abs]; exact mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
      have hz2_pos : 0 < z ^ 2 * |z - 1| := mul_pos (by linarith) (by linarith)
      have h7 : (7 / 2 : ℝ) * (z ^ 2 * |z - 1|) ≤ (6 * (q : ℝ) * x0 ^ 2) * (z ^ 2 * |z - 1|) := by
        linarith
      have h8 : (7 / 2 : ℝ) ≤ 6 * (q : ℝ) * x0 ^ 2 := le_of_mul_le_mul_right h7 hz2_pos
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * (q : ℝ))).mpr (by linarith)
    · push Not at hx0_le
      refine (min_le_left _ _).trans ?_
      rw [← sq_abs]
      exact one_le_pow₀ hx0_le.le
  have h2z_ge1 : 1 ≤ |2 * z + 1| := by
    rcases le_or_gt 0 z with hz_nn | hz_neg
    · rw [abs_of_nonneg hz_nn] at hz_ge2; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hz_neg] at hz_ge2; rw [abs_of_neg (by linarith)]; linarith
  have hzm1_sq : |z| - 1 ≤ (z - 1) ^ 2 := by
    have h2 : |z - 1| ≤ |z - 1| ^ 2 := le_self_pow₀ hzm1_pos (by decide)
    rw [sq_abs] at h2; linarith
  have hprod : |x0| * (|z| - 1) ≤ |f0| := by
    have h1 : (|z| - 1) * 1 ≤ (z - 1) ^ 2 * |2 * z + 1| :=
      mul_le_mul hzm1_sq h2z_ge1 zero_le_one (sq_nonneg _)
    have h2 : |x0| * (|z| - 1) ≤ |x0| * ((z - 1) ^ 2 * |2 * z + 1|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hsq_le : (|x0| * (|z| - 1)) ^ 2 ≤ |f0| ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (by linarith)) hprod 2
  rw [mul_pow, sq_abs, sq_abs] at hsq_le
  exact (mul_le_mul_of_nonneg_right hx0_sq_ge (sq_nonneg _)).trans hsq_le

private lemma pz_val_eq_mul_bracket {q : ℕ} {x0 x1 x2 zk Qk : ℝ}
    (hx0 : x0 ≠ 0) (hQ : Qk ≠ 0) (hden : (Qk / x0) ^ 2 - 1 ≠ 0)
    (hx2 : x2 = x0 * x1 / Qk)
    (hrel : x1 ^ 2 * (Qk ^ 2 - x0 ^ 2) = 6 * (q : ℝ) * x0 ^ 2 * zk ^ 2 * (zk - 1) * Qk) :
    x0 * (zk - 1) ^ 2 * (2 * zk + 1) + x1 * x2 =
      x0 * ((zk - 1) ^ 2 * (2 * zk + 1) +
        6 * (q : ℝ) * zk ^ 2 * (zk - 1) / ((Qk / x0) ^ 2 - 1)) := by
  have hsub : Qk ^ 2 - x0 ^ 2 ≠ 0 := by
    intro h0; apply hden
    rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero 2 hx0)]
    linarith
  have h1 : x1 * x2 = x0 * (6 * (q : ℝ) * zk ^ 2 * (zk - 1) / ((Qk / x0) ^ 2 - 1)) := by
    rw [hx2, div_pow]
    field_simp [hx0, hQ, hsub]
    linear_combination hrel
  rw [h1]; ring

/-- For all $d, q \ge 1$, the tangency value set at infinity of the Păunescu–Zaharia polynomial map
satisfies $T_\infty(f_{d,q}) = \emptyset$. -/
theorem tangencyValuesAtInf_paunescuZahariaMap {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    tangencyValuesAtInf (paunescuZahariaMap d q) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro t ⟨xOrig, hxOrig_tan, hxOrig_norm, hxOrig_f⟩
  have hxOrig_f0 : Tendsto (fun k ↦ paunescuZahariaMap d q (xOrig k) 0) atTop (𝓝 (t 0)) :=
    tendsto_apply_of_tendsto hxOrig_f 0
  have hev_good : ∀ᶠ k in atTop, xOrig k ≠ 0 ∧ xOrig k 1 ≠ 0 := by
    have h1 : ∀ᶠ k in atTop, |t 0| + 1 < ‖xOrig k‖ :=
      hxOrig_norm.eventually (eventually_gt_atTop (|t 0| + 1))
    have h2 : ∀ᶠ k in atTop, |paunescuZahariaMap d q (xOrig k) 0| < |t 0| + 1 := by
      have hdist := (Metric.tendsto_nhds.mp hxOrig_f0) 1 zero_lt_one
      refine hdist.mono fun k hk ↦ ?_
      rw [Real.dist_eq] at hk
      linarith [abs_sub_abs_le_abs_sub (paunescuZahariaMap d q (xOrig k) 0) (t 0)]
    refine (h1.and h2).mono fun k ⟨hn, hf⟩ ↦ ?_
    have hne : xOrig k ≠ 0 := fun h0 ↦ by simp [h0] at hn; linarith [abs_nonneg (t 0)]
    refine ⟨hne, fun hx1 ↦ ?_⟩
    rcases tangency_relations_paunescuZaharia hd hq (hxOrig_tan k) hne with ⟨_, heq⟩ | ⟨_, h1ne, _⟩
    · linarith
    · exact h1ne hx1
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev_good
  let y : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ xOrig (k + k₀)
  have hy_norm : Tendsto (fun k ↦ ‖y k‖) atTop atTop :=
    hxOrig_norm.comp (tendsto_add_atTop_nat k₀)
  have hy_f0 : Tendsto (fun k ↦ paunescuZahariaMap d q (y k) 0) atTop (𝓝 (t 0)) :=
    hxOrig_f0.comp (tendsto_add_atTop_nat k₀)
  have hy_rel : ∀ k, y k 0 ≠ 0 ∧ y k 1 ≠ 0 ∧ (y k 0) ^ d * (y k 1) ^ q ≠ 1 ∧
      pzAuxPoly d ((y k 0) ^ d * (y k 1) ^ q) ≠ 0 ∧
      y k 2 = y k 0 * y k 1 / pzAuxPoly d ((y k 0) ^ d * (y k 1) ^ q) ∧
      (y k 1) ^ 2 * (pzAuxPoly d ((y k 0) ^ d * (y k 1) ^ q) ^ 2 - (y k 0) ^ 2) =
        6 * (q : ℝ) * (y k 0) ^ 2 * ((y k 0) ^ d * (y k 1) ^ q) ^ 2 *
          ((y k 0) ^ d * (y k 1) ^ q - 1) * pzAuxPoly d ((y k 0) ^ d * (y k 1) ^ q) := fun k ↦ by
    obtain ⟨hne, hx1ne⟩ := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    rcases tangency_relations_paunescuZaharia hd hq (hxOrig_tan (k + k₀)) hne with ⟨hx1, _⟩ | hrel
    · exact absurd hx1 hx1ne
    · exact hrel
  let z : ℕ → ℝ := fun k ↦ (y k 0) ^ d * (y k 1) ^ q
  have hQ_cont : Continuous (pzAuxPoly d) := by unfold pzAuxPoly; fun_prop
  rcases tendsto_abs_atTop_or_exists_subseq_tendsto z with hz_inf | ⟨zStar, φ₁, hφ₁, hz_lim⟩
  · have hsq_inf : Tendsto (fun k ↦ (paunescuZahariaMap d q (y k) 0) ^ 2) atTop atTop := by
      have c_pos : 0 < min 1 (7 / (12 * (q : ℝ))) := lt_min zero_lt_one (by positivity)
      have hsub : Tendsto (fun k ↦ |z k| - 1) atTop atTop :=
        hz_inf.atTop_add tendsto_const_nhds
      have hpow : Tendsto (fun k ↦ (|z k| - 1) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hsub
      have hmul : Tendsto (fun k ↦ min 1 (7 / (12 * (q : ℝ))) * (|z k| - 1) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop c_pos hpow
      refine tendsto_atTop_mono' atTop ?_ hmul
      filter_upwards [hz_inf.eventually (eventually_ge_atTop 2)] with k hk
      obtain ⟨hx0, _, _, _, hx2, hrel⟩ := hy_rel k
      exact pz_large_z_algebra hd hq hx0 rfl hk
        (paunescuZahariaMap_apply_factored d q (y k)) hx2 hrel
    exact not_tendsto_atTop_of_tendsto_nhds (hy_f0.pow 2) hsq_inf
  · rcases tendsto_abs_atTop_or_exists_subseq_tendsto (fun k ↦ y (φ₁ k) 0) with
      hy0_inf | ⟨x₀Star, φ₂, hφ₂, hy0_lim⟩
    · let u : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ y (φ₁ k)
      have hu_f0 : Tendsto (fun k ↦ paunescuZahariaMap d q (u k) 0) atTop (𝓝 (t 0)) :=
        hy_f0.comp hφ₁.tendsto_atTop
      have hQu_lim : Tendsto (fun k ↦ pzAuxPoly d (z (φ₁ k))) atTop (𝓝 (pzAuxPoly d zStar)) :=
        (hQ_cont.tendsto zStar).comp hz_lim
      have hr_zero : Tendsto (fun k ↦ pzAuxPoly d (z (φ₁ k)) / u k 0) atTop (𝓝 0) :=
        tendsto_zero_of_abs_tendsto_zero
          (by simpa only [abs_div] using hQu_lim.abs.div_atTop hy0_inf)
      have hden_lim : Tendsto (fun k ↦ (pzAuxPoly d (z (φ₁ k)) / u k 0) ^ 2 - 1) atTop (𝓝 (-1)) :=
        by simpa using (hr_zero.pow 2).sub tendsto_const_nhds
      have hden_neg : ∀ᶠ k in atTop, (pzAuxPoly d (z (φ₁ k)) / u k 0) ^ 2 - 1 < 0 :=
        hden_lim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      have hzStar_ne1 : zStar ≠ 1 := by
        intro hz1
        subst hz1
        have hquad1 : 0 < (6 * (d : ℝ) + 2) * (1 : ℝ) ^ 2 - 1 - 1 := by
          have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hquad_lim : Tendsto
            (fun k ↦ (6 * (d : ℝ) + 2) * (z (φ₁ k)) ^ 2 - z (φ₁ k) - 1) atTop
            (𝓝 ((6 * (d : ℝ) + 2) * (1 : ℝ) ^ 2 - 1 - 1)) :=
          (((hz_lim.pow 2).const_mul (6 * (d : ℝ) + 2)).sub hz_lim).sub tendsto_const_nhds
        have hquad_ev := hquad_lim.eventually (lt_mem_nhds hquad1)
        obtain ⟨k, hneg_k, hpos_k⟩ := (hden_neg.and hquad_ev).exists
        obtain ⟨hx0, hx1, hzne1, _, _, hrel⟩ := hy_rel (φ₁ k)
        have hzmQ_pos : 0 < (z (φ₁ k) - 1) * pzAuxPoly d (z (φ₁ k)) := by
          unfold pzAuxPoly
          have hsq_pos : 0 < (z (φ₁ k) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzne1)
          have heq : (z (φ₁ k) - 1) *
              ((z (φ₁ k) - 1) * ((6 * (d : ℝ) + 2) * z (φ₁ k) ^ 2 - z (φ₁ k) - 1)) =
              (z (φ₁ k) - 1) ^ 2 * ((6 * (d : ℝ) + 2) * z (φ₁ k) ^ 2 - z (φ₁ k) - 1) := by ring
          rw [heq]; exact mul_pos hsq_pos hpos_k
        have hrhs_pos : 0 ≤ 6 * (q : ℝ) * (u k 0) ^ 2 * (z (φ₁ k)) ^ 2 *
            ((z (φ₁ k) - 1) * pzAuxPoly d (z (φ₁ k))) :=
          mul_nonneg (by positivity) hzmQ_pos.le
        have hsub_neg : pzAuxPoly d (z (φ₁ k)) ^ 2 - (u k 0) ^ 2 < 0 := by
          have hdiv : pzAuxPoly d (z (φ₁ k)) ^ 2 / (u k 0) ^ 2 < 1 := by
            rw [← div_pow]; linarith
          linarith [(div_lt_one (sq_pos_of_ne_zero hx0)).mp hdiv]
        have hlhs_neg : (u k 1) ^ 2 * (pzAuxPoly d (z (φ₁ k)) ^ 2 - (u k 0) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx1) hsub_neg
        have hrhs_eq : 6 * (q : ℝ) * (u k 0) ^ 2 * (z (φ₁ k)) ^ 2 *
            ((z (φ₁ k) - 1) * pzAuxPoly d (z (φ₁ k))) =
            6 * (q : ℝ) * (y (φ₁ k) 0) ^ 2 * ((y (φ₁ k) 0) ^ d * (y (φ₁ k) 1) ^ q) ^ 2 *
              ((y (φ₁ k) 0) ^ d * (y (φ₁ k) 1) ^ q - 1) *
              pzAuxPoly d ((y (φ₁ k) 0) ^ d * (y (φ₁ k) 1) ^ q) := by
          dsimp [u, z]; ring
        linarith
      let B : ℕ → ℝ := fun k ↦ (z (φ₁ k) - 1) ^ 2 * (2 * z (φ₁ k) + 1) +
        6 * (q : ℝ) * (z (φ₁ k)) ^ 2 * (z (φ₁ k) - 1) /
          ((pzAuxPoly d (z (φ₁ k)) / u k 0) ^ 2 - 1)
      let BStar : ℝ := -(zStar - 1) * ((6 * (q : ℝ) - 2) * zStar ^ 2 + zStar + 1)
      have hB_lim : Tendsto B atTop (𝓝 BStar) := by
        have hlim1 : Tendsto (fun k ↦ (z (φ₁ k) - 1) ^ 2 * (2 * z (φ₁ k) + 1)) atTop
            (𝓝 ((zStar - 1) ^ 2 * (2 * zStar + 1))) :=
          ((hz_lim.sub tendsto_const_nhds).pow 2).mul
            ((hz_lim.const_mul 2).add tendsto_const_nhds)
        have hlim2 : Tendsto (fun k ↦ 6 * (q : ℝ) * (z (φ₁ k)) ^ 2 * (z (φ₁ k) - 1)) atTop
            (𝓝 (6 * (q : ℝ) * zStar ^ 2 * (zStar - 1))) :=
          ((hz_lim.pow 2).const_mul (6 * (q : ℝ))).mul (hz_lim.sub tendsto_const_nhds)
        have hlim := hlim1.add (hlim2.div hden_lim (by norm_num))
        convert hlim using 2
        dsimp [BStar]; ring
      have hBStar_ne : BStar ≠ 0 := by
        have hq_cast : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpos : 0 < (6 * (q : ℝ) - 2) * zStar ^ 2 + zStar + 1 := by
          nlinarith [sq_nonneg (2 * zStar + 1 / 4)]
        exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hzStar_ne1)) hpos.ne'
      have hfu_eq : ∀ᶠ k in atTop, paunescuZahariaMap d q (u k) 0 = u k 0 * B k := by
        refine hden_neg.mono fun k hneg_k ↦ ?_
        obtain ⟨hx0, _, _, hQ_ne, hx2, hrel⟩ := hy_rel (φ₁ k)
        rw [paunescuZahariaMap_apply_factored]
        exact pz_val_eq_mul_bracket hx0 hQ_ne hneg_k.ne hx2 hrel
      have habs_inf : Tendsto (fun k ↦ |paunescuZahariaMap d q (u k) 0|) atTop atTop := by
        have hB_ev : ∀ᶠ k in atTop, |BStar| / 2 ≤ |B k| :=
          hB_lim.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hBStar_ne)))
            |>.mono fun _ hk ↦ hk.le
        have hmul_inf : Tendsto (fun k ↦ (|BStar| / 2) * |u k 0|) atTop atTop :=
          Tendsto.const_mul_atTop (half_pos (abs_pos.mpr hBStar_ne)) hy0_inf
        refine tendsto_atTop_mono' atTop ?_ hmul_inf
        filter_upwards [hfu_eq, hB_ev] with k hfk hBk
        rw [hfk, abs_mul (u k 0) (B k)]
        calc (|BStar| / 2) * |u k 0| = |u k 0| * (|BStar| / 2) := mul_comm _ _
          _ ≤ |u k 0| * |B k| := mul_le_mul_of_nonneg_left hBk (abs_nonneg _)
      exact not_tendsto_atTop_of_tendsto_nhds hu_f0.abs habs_inf
    · let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
      have hψ_mono : StrictMono ψ := hφ₁.comp hφ₂
      have hzψ_lim : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 zStar) := hz_lim.comp hφ₂.tendsto_atTop
      rcases tendsto_abs_atTop_or_exists_subseq_tendsto (fun k ↦ y (ψ k) 1) with
        hy1_inf | ⟨x₁Star, φ₃, hφ₃, hy1_lim⟩
      · have hQψ_lim : Tendsto (fun k ↦ pzAuxPoly d (z (ψ k))) atTop (𝓝 (pzAuxPoly d zStar)) :=
          (hQ_cont.tendsto zStar).comp hzψ_lim
        have hr_sq_sub : Tendsto (fun k ↦ (pzAuxPoly d (z (ψ k)) / y (ψ k) 0) ^ 2 - 1)
            atTop (𝓝 0) := by
          have hnum : Tendsto (fun k ↦ 6 * (q : ℝ) * (z (ψ k)) ^ 2 * (z (ψ k) - 1) *
              pzAuxPoly d (z (ψ k))) atTop
              (𝓝 (6 * (q : ℝ) * zStar ^ 2 * (zStar - 1) * pzAuxPoly d zStar)) :=
            ((((hzψ_lim.pow 2).const_mul (6 * (q : ℝ))).mul
              (hzψ_lim.sub tendsto_const_nhds)).mul hQψ_lim)
          have hden_inf : Tendsto (fun k ↦ (y (ψ k) 1) ^ 2) atTop atTop := by
            have h := (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hy1_inf
            simpa only [Function.comp_def, sq_abs] using h
          have hdiv0 : Tendsto (fun k ↦ (6 * (q : ℝ) * (z (ψ k)) ^ 2 * (z (ψ k) - 1) *
              pzAuxPoly d (z (ψ k))) / (y (ψ k) 1) ^ 2) atTop (𝓝 0) :=
            tendsto_zero_of_abs_tendsto_zero
              (by simpa only [abs_div, abs_pow, sq_abs] using hnum.abs.div_atTop hden_inf)
          refine hdiv0.congr' (Eventually.of_forall fun k ↦ ?_)
          obtain ⟨hx0, hx1, _, _, _, hrel⟩ := hy_rel (ψ k)
          field_simp [hx0, hx1]
          linarith
        have hratio_sq : Tendsto (fun k ↦ (y (ψ k) 0 / pzAuxPoly d (z (ψ k))) ^ 2)
            atTop (𝓝 1) := by
          have h1 : Tendsto (fun k ↦ (pzAuxPoly d (z (ψ k)) / y (ψ k) 0) ^ 2) atTop (𝓝 1) := by
            simpa using hr_sq_sub.add (tendsto_const_nhds (x := (1 : ℝ)))
          have hinv := h1.inv₀ one_ne_zero
          rw [inv_one] at hinv
          refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
          obtain ⟨hx0, _, _, hQ_ne, _, _⟩ := hy_rel (ψ k)
          field_simp [hx0, hQ_ne]
        have hprod12_inf : Tendsto (fun k ↦ |y (ψ k) 1 * y (ψ k) 2|) atTop atTop := by
          have hev_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ |y (ψ k) 0 / pzAuxPoly d (z (ψ k))| := by
            refine (hratio_sq.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
              fun k hk ↦ ?_
            by_contra hlt; push Not at hlt
            nlinarith [abs_nonneg (y (ψ k) 0 / pzAuxPoly d (z (ψ k))),
              sq_abs (y (ψ k) 0 / pzAuxPoly d (z (ψ k)))]
          have hy1_sq_inf : Tendsto (fun k ↦ (1 / 2 : ℝ) * |y (ψ k) 1| ^ 2) atTop atTop :=
            Tendsto.const_mul_atTop (by positivity)
              ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hy1_inf)
          refine tendsto_atTop_mono' atTop ?_ hy1_sq_inf
          filter_upwards [hev_half] with k hk
          obtain ⟨_, _, _, _, hx2, _⟩ := hy_rel (ψ k)
          have heq : y (ψ k) 1 * y (ψ k) 2 =
              (y (ψ k) 0 / pzAuxPoly d (z (ψ k))) * (y (ψ k) 1) ^ 2 := by rw [hx2]; ring
          rw [heq, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right hk (by positivity)
        have hprod12_lim : Tendsto (fun k ↦ y (ψ k) 1 * y (ψ k) 2) atTop
            (𝓝 (t 0 - x₀Star * (zStar - 1) ^ 2 * (2 * zStar + 1))) := by
          have hf_lim : Tendsto (fun k ↦ paunescuZahariaMap d q (y (ψ k)) 0) atTop (𝓝 (t 0)) :=
            hy_f0.comp hψ_mono.tendsto_atTop
          have hpoly_lim : Tendsto
              (fun k ↦ y (ψ k) 0 * (z (ψ k) - 1) ^ 2 * (2 * z (ψ k) + 1)) atTop
              (𝓝 (x₀Star * (zStar - 1) ^ 2 * (2 * zStar + 1))) :=
            (hy0_lim.mul ((hzψ_lim.sub tendsto_const_nhds).pow 2)).mul
              ((hzψ_lim.const_mul 2).add tendsto_const_nhds)
          refine (hf_lim.sub hpoly_lim).congr' (Eventually.of_forall fun k ↦ ?_)
          rw [paunescuZahariaMap_apply_factored]; dsimp only [z]; ring
        exact not_tendsto_atTop_of_tendsto_nhds hprod12_lim.abs hprod12_inf
      · let ω : ℕ → ℕ := fun k ↦ ψ (φ₃ k)
        have hω_mono : StrictMono ω := hψ_mono.comp hφ₃
        have hy0ω_lim : Tendsto (fun k ↦ y (ω k) 0) atTop (𝓝 x₀Star) :=
          hy0_lim.comp hφ₃.tendsto_atTop
        have hzω_lim : Tendsto (fun k ↦ z (ω k)) atTop (𝓝 zStar) :=
          hzψ_lim.comp hφ₃.tendsto_atTop
        have hzStar_eq : zStar = x₀Star ^ d * x₁Star ^ q :=
          tendsto_nhds_unique hzω_lim ((hy0ω_lim.pow d).mul (hy1_lim.pow q))
        have hQω_lim : Tendsto (fun k ↦ pzAuxPoly d (z (ω k))) atTop (𝓝 (pzAuxPoly d zStar)) :=
          (hQ_cont.tendsto zStar).comp hzω_lim
        have hQStar_zero : pzAuxPoly d zStar = 0 := by
          by_contra hQne
          have hy2_lim : Tendsto (fun k ↦ y (ω k) 2) atTop
              (𝓝 (x₀Star * x₁Star / pzAuxPoly d zStar)) := by
            refine ((hy0ω_lim.mul hy1_lim).div hQω_lim hQne).congr'
              (Eventually.of_forall fun k ↦ ?_)
            exact (hy_rel (ω k)).2.2.2.2.1.symm
          have hnorm_sq_lim : Tendsto (fun k ↦ ‖y (ω k)‖ ^ 2) atTop
              (𝓝 (x₀Star ^ 2 + x₁Star ^ 2 + (x₀Star * x₁Star / pzAuxPoly d zStar) ^ 2)) := by
            refine (((hy0ω_lim.pow 2).add (hy1_lim.pow 2)).add (hy2_lim.pow 2)).congr'
              (Eventually.of_forall fun k ↦ ?_)
            change (y (ω k) 0) ^ 2 + (y (ω k) 1) ^ 2 + (y (ω k) 2) ^ 2 = ‖y (ω k)‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          have hnorm_sq_inf : Tendsto (fun k ↦ ‖y (ω k)‖ ^ 2) atTop atTop :=
            (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (hy_norm.comp hω_mono.tendsto_atTop)
          exact not_tendsto_atTop_of_tendsto_nhds hnorm_sq_lim hnorm_sq_inf
        have hrel_lim1 : Tendsto
            (fun k ↦ (y (ω k) 1) ^ 2 * (pzAuxPoly d (z (ω k)) ^ 2 - (y (ω k) 0) ^ 2)) atTop
            (𝓝 (x₁Star ^ 2 * (pzAuxPoly d zStar ^ 2 - x₀Star ^ 2))) :=
          (hy1_lim.pow 2).mul ((hQω_lim.pow 2).sub (hy0ω_lim.pow 2))
        have hrel_lim2 : Tendsto
            (fun k ↦ 6 * (q : ℝ) * (y (ω k) 0) ^ 2 * (z (ω k)) ^ 2 * (z (ω k) - 1) *
              pzAuxPoly d (z (ω k))) atTop
            (𝓝 (6 * (q : ℝ) * x₀Star ^ 2 * zStar ^ 2 * (zStar - 1) * pzAuxPoly d zStar)) :=
          (((((hy0ω_lim.pow 2).const_mul (6 * (q : ℝ))).mul (hzω_lim.pow 2)).mul
            (hzω_lim.sub tendsto_const_nhds)).mul hQω_lim)
        have hrel_eq : x₁Star ^ 2 * (pzAuxPoly d zStar ^ 2 - x₀Star ^ 2) =
            6 * (q : ℝ) * x₀Star ^ 2 * zStar ^ 2 * (zStar - 1) * pzAuxPoly d zStar :=
          tendsto_nhds_unique hrel_lim1
            (hrel_lim2.congr' (Eventually.of_forall fun k ↦ (hy_rel (ω k)).2.2.2.2.2.symm))
        rw [hQStar_zero] at hrel_eq
        have hprod_zero : x₀Star * x₁Star = 0 := by nlinarith
        have hzStar_zero : zStar = 0 := by
          rw [hzStar_eq]
          rcases mul_eq_zero.mp hprod_zero with h0 | h1
          · rw [h0, zero_pow (by omega), zero_mul]
          · rw [h1, zero_pow (by omega), mul_zero]
        rw [hzStar_zero] at hQStar_zero
        norm_num [pzAuxPoly] at hQStar_zero

/-- For $1 \le d \le q$, the weak Palais–Smale value set at infinity
$K_\infty(f_{d,q})$ is empty. -/
theorem weakPalaisSmaleValuesAtInf_paunescuZahariaMap_eq_empty_of_le {d q : ℕ}
    (hd : 1 ≤ d) (hdq : d ≤ q) :
    weakPalaisSmaleValuesAtInf (paunescuZahariaMap d q) = ∅ := by
  have hq : 1 ≤ q := hd.trans hdq
  rw [eq_empty_iff_forall_notMem]
  rintro t hx_mem
  obtain ⟨x, hx_norm, -, hx_wnu⟩ := mem_weakPalaisSmaleValuesAtInf_iff.mp hx_mem
  have hgrad_le : ∀ k (i : Fin 3),
      |gradient (fun y ↦ paunescuZahariaMap d q y 0) (x k) i| ≤
        rabierNu (paunescuZahariaMap d q) (x k) := fun k i ↦ by
    rw [rabierNu_dim_one]; exact abs_apply_le_norm _ i
  have hprod01_zero : Tendsto (fun k ↦ |x k 0 * x k 1|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hx_wnu
    have hg2 : |x k 1| ≤ rabierNu (paunescuZahariaMap d q) (x k) := by
      have h := hgrad_le k 2
      rw [gradient_paunescuZahariaMap hq] at h
      simpa using h
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_norm (x k) 0) hg2 (abs_nonneg _) (norm_nonneg _)
  have hx1_zero : Tendsto (fun k ↦ |x k 1|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hx_wnu
    filter_upwards [hx_norm.eventually (eventually_ge_atTop 1)] with k hk
    have hg2 : |x k 1| ≤ rabierNu (paunescuZahariaMap d q) (x k) := by
      have h := hgrad_le k 2
      rw [gradient_paunescuZahariaMap hq] at h
      simpa using h
    exact hg2.trans (le_mul_of_one_le_left (rabierNu_nonneg _ _) hk)
  let z : ℕ → ℝ := fun k ↦ (x k 0) ^ d * (x k 1) ^ q
  have hz_zero : Tendsto z atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_tendsto_zero ?_
    have hpow0 : Tendsto (fun k ↦ |x k 0 * x k 1| ^ d) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : d ≠ 0)] using hprod01_zero.pow d
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hpow0
    filter_upwards [hx1_zero.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hsplit : z k = (x k 0 * x k 1) ^ d * (x k 1) ^ (q - d) := by
      dsimp [z]; rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hdq]
    rw [hsplit, abs_mul, abs_pow, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) d)
      (pow_le_one₀ (abs_nonneg _) hk.le)
  have hQ_lim : Tendsto (fun k ↦ pzAuxPoly d (z k)) atTop (𝓝 1) := by
    have hcont : Continuous (pzAuxPoly d) := by unfold pzAuxPoly; fun_prop
    have hQ0 : pzAuxPoly d 0 = 1 := by simp [pzAuxPoly]
    have h := (hcont.tendsto 0).comp hz_zero
    simpa only [Function.comp_def, hQ0] using h
  have hev_nu : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ rabierNu (paunescuZahariaMap d q) (x k) := by
    refine (hQ_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun k hk ↦ ?_
    have hg0 : |pzAuxPoly d (z k)| ≤ rabierNu (paunescuZahariaMap d q) (x k) := by
      have h := hgrad_le k 0
      rw [gradient_paunescuZahariaMap hq] at h
      simpa [z] using h
    exact (hk.le.trans (le_abs_self _)).trans hg0
  have hev_norm : ∀ᶠ k in atTop, (2 : ℝ) ≤ ‖x k‖ :=
    hx_norm.eventually (eventually_ge_atTop 2)
  have hev_lt1 : ∀ᶠ k in atTop, ‖x k‖ * rabierNu (paunescuZahariaMap d q) (x k) < 1 :=
    hx_wnu.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k, ⟨hnu_k, hnorm_k⟩, hlt_k⟩ := ((hev_nu.and hev_norm).and hev_lt1).exists
  nlinarith [rabierNu_nonneg (paunescuZahariaMap d q) (x k)]

/-- For $1 \le q < d$, $0 \in K_\infty(f_{d,q})$. -/
theorem zero_mem_weakPalaisSmaleValuesAtInf_paunescuZahariaMap_of_lt {d q : ℕ}
    (hq : 1 ≤ q) (hgt : q < d) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ weakPalaisSmaleValuesAtInf (paunescuZahariaMap d q) := by
  rw [mem_weakPalaisSmaleValuesAtInf_iff]
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let x : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![r k ^ q, (r k)⁻¹ ^ d, 0]
  have hr_ge1 : ∀ k, 1 ≤ r k := fun k ↦ by dsimp [r]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hr_pos : ∀ k, 0 < r k := fun k ↦ zero_lt_one.trans_le (hr_ge1 k)
  have hr_ne : ∀ k, r k ≠ 0 := fun k ↦ (hr_pos k).ne'
  have hz_eq1 : ∀ k, (x k 0) ^ d * (x k 1) ^ q = 1 := fun k ↦ by
    change (r k ^ q) ^ d * ((r k)⁻¹ ^ d) ^ q = 1
    rw [← pow_mul, ← pow_mul, mul_comm q d, ← mul_pow, mul_inv_cancel₀ (hr_ne k), one_pow]
  have hfx : ∀ k, paunescuZahariaMap d q (x k) = 0 := fun k ↦ by
    ext i; fin_cases i
    rw [Fin.zero_eta, paunescuZahariaMap_apply_factored, hz_eq1 k]
    have hx2 : x k 2 = 0 := rfl
    rw [hx2]; simp
  have hr_tend : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨x, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun k ↦ ?_) hr_tend
    have hpow : r k ≤ r k ^ q := le_self_pow₀ (hr_ge1 k) (by omega)
    have hcoord : r k ^ q ≤ ‖x k‖ := by
      have h := abs_apply_le_norm (x k) 0
      change |r k ^ q| ≤ ‖x k‖ at h
      rwa [abs_of_pos (pow_pos (hr_pos k) q)] at h
    exact hpow.trans hcoord
  · simp_rw [hfx]; exact tendsto_const_nhds
  · have hnu : ∀ k, rabierNu (paunescuZahariaMap d q) (x k) = (r k)⁻¹ ^ d := fun k ↦ by
      rw [rabierNu_dim_one, gradient_paunescuZahariaMap hq (x k)]
      have hQ1 : pzAuxPoly d ((x k 0) ^ d * (x k 1) ^ q) = 0 := by
        rw [hz_eq1 k]; simp [pzAuxPoly]
      have hg1 : 6 * (q : ℝ) * (x k 0) ^ (2 * d + 1) * (x k 1) ^ (2 * q - 1) *
          ((x k 0) ^ d * (x k 1) ^ q - 1) + x k 2 = 0 := by
        rw [hz_eq1 k]; change _ + (0 : ℝ) = 0; ring
      rw [hQ1, hg1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      change √(‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(r k)⁻¹ ^ d‖ ^ 2) = (r k)⁻¹ ^ d
      have hnn : 0 ≤ (r k)⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr (hr_pos k).le) d
      rw [norm_zero, Real.norm_of_nonneg hnn, zero_pow (by decide), zero_add, zero_add,
        Real.sqrt_sq hnn]
    have hbound : ∀ k, ‖x k‖ * rabierNu (paunescuZahariaMap d q) (x k) ≤ 2 / r k := fun k ↦ by
      have hinv_le1 : (r k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hr_ge1 k)
      have hinv_d_le : (r k)⁻¹ ^ d ≤ r k ^ q :=
        (pow_le_one₀ (inv_nonneg.mpr (hr_pos k).le) hinv_le1).trans
          (one_le_pow₀ (hr_ge1 k))
      have hnorm_le : ‖x k‖ ≤ 2 * r k ^ q := by
        have hnsq : ‖x k‖ ^ 2 = (r k ^ q) ^ 2 + ((r k)⁻¹ ^ d) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          change (r k ^ q) ^ 2 + ((r k)⁻¹ ^ d) ^ 2 + (0 : ℝ) ^ 2 = _
          ring
        have hrq_nn : 0 ≤ r k ^ q := pow_nonneg (hr_pos k).le q
        have hinv_nn : 0 ≤ (r k)⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr (hr_pos k).le) d
        nlinarith [norm_nonneg (x k)]
      rw [hnu k]
      have hstep1 : ‖x k‖ * (r k)⁻¹ ^ d ≤ 2 * r k ^ q * (r k)⁻¹ ^ d :=
        mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg (inv_nonneg.mpr (hr_pos k).le) d)
      have hd_split : d = q + 1 + (d - q - 1) := by omega
      have hstep2 : 2 * r k ^ q * (r k)⁻¹ ^ d =
          2 * (r k)⁻¹ * (r k)⁻¹ ^ (d - q - 1) := by
        conv_lhs => rw [hd_split, pow_add, pow_add, pow_one]
        have hcancel : r k ^ q * (r k)⁻¹ ^ q = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (hr_ne k), one_pow]
        calc 2 * r k ^ q * ((r k)⁻¹ ^ q * (r k)⁻¹ * (r k)⁻¹ ^ (d - q - 1))
            = 2 * (r k ^ q * (r k)⁻¹ ^ q) * (r k)⁻¹ * (r k)⁻¹ ^ (d - q - 1) := by ring
          _ = 2 * (r k)⁻¹ * (r k)⁻¹ ^ (d - q - 1) := by rw [hcancel, mul_one]
      have hstep3 : 2 * (r k)⁻¹ * (r k)⁻¹ ^ (d - q - 1) ≤ 2 / r k := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (inv_nonneg.mpr (hr_pos k).le) hinv_le1)
      exact hstep1.trans (hstep2.le.trans hstep3)
    exact squeeze_zero
      (fun k ↦ mul_nonneg (norm_nonneg _) (rabierNu_nonneg _ _))
      hbound
      (tendsto_const_nhds.div_atTop hr_tend)

/-- For $d, q \ge 1$, the weak Palais–Smale value set at infinity of `paunescuZahariaMap d q`
satisfies $K_\infty(f_{d,q}) = \emptyset$ if and only if $d \le q$. -/
theorem weakPalaisSmaleValuesAtInf_paunescuZahariaMap_eq_empty_iff {d q : ℕ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) :
    weakPalaisSmaleValuesAtInf (paunescuZahariaMap d q) = ∅ ↔ d ≤ q := by
  refine ⟨fun hemp ↦ ?_, weakPalaisSmaleValuesAtInf_paunescuZahariaMap_eq_empty_of_le hd⟩
  by_contra hnot
  have hmem := zero_mem_weakPalaisSmaleValuesAtInf_paunescuZahariaMap_of_lt (d := d) hq (by omega)
  rw [hemp] at hmem
  exact hmem

/-- For $d, q \ge 1$, the weak Palais–Smale value set at infinity of `paunescuZahariaMap d q`
satisfies $K_\infty(f_{d,q}) \ne \emptyset$ if and only if $q < d$. -/
theorem weakPalaisSmaleValuesAtInf_paunescuZahariaMap_nonempty_iff {d q : ℕ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) :
    (weakPalaisSmaleValuesAtInf (paunescuZahariaMap d q)).Nonempty ↔ q < d := by
  rw [nonempty_iff_ne_empty, Ne,
    weakPalaisSmaleValuesAtInf_paunescuZahariaMap_eq_empty_iff hd hq, not_le]

/-- Whenever $1 \le q < d$, the Păunescu–Zaharia polynomial map exhibits strict inclusion
$T_\infty(f_{d,q}) \subsetneq K_\infty(f_{d,q})$ between its tangency and weak Palais–Smale value
sets at infinity. -/
theorem tangencyValuesAtInf_ssubset_weakPalaisSmaleValuesAtInf_paunescuZahariaMap {d q : ℕ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hgt : q < d) :
    tangencyValuesAtInf (paunescuZahariaMap d q) ⊂
      weakPalaisSmaleValuesAtInf (paunescuZahariaMap d q) := by
  rw [tangencyValuesAtInf_paunescuZahariaMap hd hq, empty_ssubset]
  exact ⟨0, zero_mem_weakPalaisSmaleValuesAtInf_paunescuZahariaMap_of_lt hq hgt⟩

end PaunescuZaharia

end Papers.arxiv_1611_07108
