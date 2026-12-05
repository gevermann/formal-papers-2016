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

public import Papers.arxiv_1611_07108.ParetoValues
public import Papers.arxiv_1611_07108.TangencyVariety

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Tangency Values at Infinity and Dimension Bounds for Pareto Values

Formalizes Proposition 3.1 and Theorem 3.1 under standard Lean axioms for Do Sang Kim,
Tien-Son Pham, and Nguyen Van Tuyen, *On the existence of Pareto solutions for polynomial vector
optimization problems* (`arXiv:1611.07108`), and re-exports `ParetoValues` and `TangencyVariety`.

## Main declarations

- `Papers.arxiv_1611_07108.proposition_3_1`: closedness, semi-algebraicity, and dimension
  bound $\dim T_\infty(f) \le m - 1$.
- `Papers.arxiv_1611_07108.theorem_3_1`: the inclusions
  $\mathrm{val}(\mathrm{VP}) \subseteq \mathrm{val}^w(\mathrm{VP}) \subseteq
  K_0(f) \cup T_\infty(f)$, semi-algebraicity, and $\dim \mathrm{val}(\mathrm{VP}) \le m - 1$
  and $\dim \mathrm{val}^w(\mathrm{VP}) \le m - 1$.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`:
- Section 3.2 (lines 314–374): Proposition 3.1, Theorem 3.1.
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

section Prop31AndTheorem31

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For any map $f \colon \mathbb{R}^n \to \mathbb{R}^m$, $T_\infty(f)$ is closed. -/
theorem isClosed_tangencyValuesAtInf (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsClosed (tangencyValuesAtInf f) := by
  rw [← isSeqClosed_iff_isClosed]
  intro tSeq t htSeq ht_lim
  choose x hx_var hx_norm hx_f using htSeq
  have hstep : ∀ k : ℕ, ∃ l : ℕ,
      (k : ℝ) ≤ ‖x k l‖ ∧ dist (f (x k l)) (tSeq k) < 1 / (k + 1 : ℝ) :=
    fun k ↦ (((hx_norm k).eventually (eventually_ge_atTop (k : ℝ))).and
      (Metric.tendsto_nhds.mp (hx_f k) (1 / (k + 1 : ℝ)) (by positivity))).exists
  choose l hl_norm hl_dist using hstep
  refine ⟨fun k ↦ x k (l k), fun k ↦ hx_var k (l k), ?_, ?_⟩
  · exact tendsto_atTop_mono hl_norm tendsto_natCast_atTop_atTop
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ :=
      (Metric.tendsto_nhds.mp ht_lim (ε / 2) (half_pos hε)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [eventually_ge_atTop (max K₁ (K₂ + 1))] with k hk
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : K₂ + 1 ≤ k := (le_max_right _ _).trans hk
    have h1 : dist (f (x k (l k))) (tSeq k) < ε / 2 := by
      refine (hl_dist k).trans_le ?_
      have hcast : (K₂ + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk₂
      calc (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (K₂ + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hcast
        _ ≤ ε / 2 := hK₂.le
    calc dist (f (x k (l k))) t ≤ dist (f (x k (l k))) (tSeq k) + dist (tSeq k) t :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hK₁ k hk₁)
      _ = ε := add_halves ε

private lemma mem_tangencyValuesAtInf_iff_forall_exists (t : EuclideanSpace ℝ (Fin m)) :
    t ∈ tangencyValuesAtInf f ↔
      ∀ ε > (0 : ℝ), ∀ R : ℝ, ∃ x ∈ tangencyVariety f, R < ‖x‖ ∧ dist (f x) t < ε := by
  constructor
  · rintro ⟨x, hx_var, hx_norm, hx_f⟩ ε hε R
    obtain ⟨k, hRk, hfk⟩ :=
      ((hx_norm.eventually (eventually_gt_atTop R)).and
        (Metric.tendsto_nhds.mp hx_f ε hε)).exists
    exact ⟨x k, hx_var k, hRk, hfk⟩
  · intro h
    have hstep : ∀ k : ℕ, ∃ x ∈ tangencyVariety f,
        (k : ℝ) < ‖x‖ ∧ dist (f x) t < 1 / (k + 1 : ℝ) :=
      fun k ↦ h (1 / (k + 1 : ℝ)) (by positivity) (k : ℝ)
    choose x hx_var hx_norm hx_f using hstep
    refine ⟨x, hx_var, tendsto_atTop_mono (fun k ↦ (hx_norm k).le) tendsto_natCast_atTop_atTop, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop K] with k hk
    have hcast : (K + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    exact (hx_f k).trans_le ((one_div_le_one_div_of_le (by positivity) hcast).trans hK.le)

/-- For any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $T_\infty(f)$ is semi-algebraic. -/
theorem IsPolynomialMap.isEuclidSemialgebraic_tangencyValuesAtInf (hf : IsPolynomialMap f) :
    IsEuclidSemialgebraic (tangencyValuesAtInf f) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 < u 0}
  have hB : IsEuclidSemialgebraic B := by
    rw [isEuclidSemialgebraic_iff]
    convert TauCeti.isSemialgebraic_eval_pos (X 0 : MvPolynomial (Fin 2) ℝ) using 1
    ext u; simp [B]
  let S : Set (EuclideanSpace ℝ (Fin n)) := tangencyVariety f
  have hS : IsEuclidSemialgebraic S := hf.isEuclidSemialgebraic_tangencyVariety
  let C2 : Set (EuclideanSpace ℝ (Fin (m + 2)) × EuclideanSpace ℝ (Fin n)) :=
    {q |
      let t : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (q.1.ofLp ∘ Fin.castAdd 2)
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (q.1.ofLp ∘ Fin.natAdd m)
      u 1 < ‖q.2‖ ∧ ∑ i : Fin m, (f q.2 i - t i) ^ 2 < u 0 ^ 2}
  have hC2 : IsEuclidProdSemialgebraic C2 := by
    obtain ⟨p, hp⟩ := hf
    rw [isEuclidProdSemialgebraic_iff_sum]
    let p_ext : Fin m → MvPolynomial (Fin (m + 2) ⊕ Fin n) ℝ :=
      fun i ↦ MvPolynomial.rename Sum.inr (p i)
    let P1 : MvPolynomial (Fin (m + 2) ⊕ Fin n) ℝ :=
      ∑ j : Fin n, X (Sum.inr j) ^ 2
    let Q1 : MvPolynomial (Fin (m + 2) ⊕ Fin n) ℝ :=
      X (Sum.inl (Fin.natAdd m 1))
    let P2 : MvPolynomial (Fin (m + 2) ⊕ Fin n) ℝ :=
      ∑ i : Fin m, (p_ext i - X (Sum.inl (Fin.castAdd 2 i))) ^ 2
    let Q2 : MvPolynomial (Fin (m + 2) ⊕ Fin n) ℝ :=
      X (Sum.inl (Fin.natAdd m 0)) ^ 2
    have hnorm : TauCeti.IsSemialgebraic {w : Fin (m + 2) ⊕ Fin n → ℝ |
        w (Sum.inl (Fin.natAdd m 1)) < ‖WithLp.toLp 2 (w ∘ Sum.inr)‖} := by
      let neg_cond : TauCeti.IsSemialgebraic {w : Fin (m + 2) ⊕ Fin n → ℝ |
          MvPolynomial.eval w Q1 < 0} := TauCeti.isSemialgebraic_eval_lt Q1 0
      let sq_cond : TauCeti.IsSemialgebraic {w : Fin (m + 2) ⊕ Fin n → ℝ |
          MvPolynomial.eval w (Q1 ^ 2) < MvPolynomial.eval w P1} :=
        TauCeti.isSemialgebraic_eval_lt (Q1 ^ 2) P1
      convert neg_cond.union sq_cond using 1
      ext w
      simp only [mem_ofPred_eq, mem_union, map_pow, eval_X, Q1, P1, map_sum]
      have hnorm_sq : ‖WithLp.toLp 2 (w ∘ Sum.inr)‖ ^ 2 = ∑ j : Fin n, w (Sum.inr j) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      constructor
      · intro h
        by_cases hw : w (Sum.inl (Fin.natAdd m 1)) < 0
        · exact Or.inl hw
        · push Not at hw
          refine Or.inr ?_
          rw [← hnorm_sq]
          exact sq_lt_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (w ∘ Sum.inr))]) h
      · rintro (hw | hsq)
        · exact hw.trans_le (norm_nonneg _)
        · rw [← hnorm_sq] at hsq
          exact (lt_of_abs_lt (sq_lt_sq.mp hsq)).trans_le (abs_of_nonneg (norm_nonneg _)).le
    have hdist : TauCeti.IsSemialgebraic {w : Fin (m + 2) ⊕ Fin n → ℝ |
        MvPolynomial.eval w P2 < MvPolynomial.eval w Q2} :=
      TauCeti.isSemialgebraic_eval_lt P2 Q2
    convert hnorm.inter hdist using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, C2, P2, Q2, p_ext, map_sum, map_pow,
      map_sub, eval_X, eval_rename]
    refine and_congr_right fun _ ↦ ?_
    have hsum_eq :
        ∑ i : Fin m,
            ((f (WithLp.toLp 2 (w ∘ Sum.inr))).ofLp i - w (Sum.inl (Fin.castAdd 2 i))) ^ 2 =
          ∑ i : Fin m,
            (MvPolynomial.eval (w ∘ Sum.inr) (p i) - w (Sum.inl (Fin.castAdd 2 i))) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hp (WithLp.toLp 2 (w ∘ Sum.inr)) i]
    change ∑ i : Fin m,
        ((f (WithLp.toLp 2 (w ∘ Sum.inr))).ofLp i - w (Sum.inl (Fin.castAdd 2 i))) ^ 2 <
        w (Sum.inl (Fin.natAdd m 0)) ^ 2 ↔
      ∑ i : Fin m, (MvPolynomial.eval (w ∘ Sum.inr) (p i) - w (Sum.inl (Fin.castAdd 2 i))) ^ 2 <
        w (Sum.inl (Fin.natAdd m 0)) ^ 2
    exact iff_of_eq (congrArg (· < _) hsum_eq)
  let tuBad : Set (EuclideanSpace ℝ (Fin (m + 2))) :=
    {z | z ∈ univ ∧ ∃ x ∈ S, (z, x) ∈ C2}
  have htuBad : IsEuclidSemialgebraic tuBad :=
    isEuclidSemialgebraic_setOf_exists isEuclidSemialgebraic_univ hS hC2
  let P_tu : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 2)) :=
    {p | (WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)) ∈ tuBad}
  have hP_tu : IsEuclidProdSemialgebraic P_tu := by
    rw [isEuclidProdSemialgebraic_iff_sum]
    rw [isEuclidSemialgebraic_iff,
      ← TauCeti.isSemialgebraic_preimage_comp_equiv
        (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ Fin (m + 2)).symm] at htuBad
    convert htuBad using 1
    ext w
    simp only [P_tu, mem_preimage, mem_ofPred_eq]
    have h_app : WithLp.toLp 2 (Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr)) =
        WithLp.toLp 2 (w ∘ finSumFinEquiv.symm) := by
      ext k
      change Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr) k = (w ∘ finSumFinEquiv.symm) k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp
      · simp
    rw [h_app]
  have heq : tangencyValuesAtInf f = {t ∈ univ | ∀ u ∈ B, (t, u) ∈ P_tu} := by
    ext t
    rw [mem_tangencyValuesAtInf_iff_forall_exists]
    simp only [mem_ofPred_eq, mem_univ, true_and, B, P_tu, tuBad, C2, S]
    constructor
    · intro h u hu
      obtain ⟨x, hx_var, hR, hfx⟩ := h (u 0) hu (u 1)
      refine ⟨x, hx_var, ?_, ?_⟩
      · simpa [Fin.append_right] using hR
      · have hsq : dist (f x) t ^ 2 < (u 0) ^ 2 := by nlinarith [dist_nonneg (x := f x) (y := t)]
        rw [EuclideanSpace.dist_sq_eq] at hsq
        change ∑ i : Fin m, ((f x).ofLp i -
            (Fin.append t.ofLp u.ofLp ∘ Fin.castAdd 2) i) ^ 2 <
          (Fin.append t.ofLp u.ofLp ∘ Fin.natAdd m) 0 ^ 2
        simpa [Fin.append_left, Fin.append_right, Real.dist_eq, sq_abs] using hsq
    · intro h ε hε R
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, R]
      have huB : 0 < u 0 := hε
      obtain ⟨x, hx_var, hR, hdist⟩ := h u huB
      refine ⟨x, hx_var, ?_, ?_⟩
      · simpa [u, Fin.append_right] using hR
      · have hdist_sq : dist (f x) t ^ 2 < ε ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          have hdist' : ∑ i : Fin m, ((f x).ofLp i - t.ofLp i) ^ 2 < u.ofLp 0 ^ 2 := by
            simpa [Fin.append_left, Fin.append_right] using hdist
          simpa [u, Real.dist_eq, sq_abs] using hdist'
        have hnn : 0 ≤ dist (f x) t := dist_nonneg
        nlinarith
  rw [heq]
  exact isEuclidSemialgebraic_setOf_forall isEuclidSemialgebraic_univ hB hP_tu

private lemma tangencyVariety_eq_criticalPoints_snoc_norm_sq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Differentiable ℝ f) :
    tangencyVariety f =
      {x | ¬ Function.Surjective
        (fderiv ℝ (fun y ↦
          (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (f y).ofLp (‖y‖ ^ 2)) :
            EuclideanSpace ℝ (Fin (m + 1)))) x)} := by
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (f y).ofLp (‖y‖ ^ 2))
  have hΦ_diff : Differentiable ℝ Φ := fun x ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ (Φ y).ofLp) x := by
      rw [differentiableAt_pi]
      intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (Φ y).ofLp (Fin.last m)) =
            fun y ↦ ‖y‖ ^ 2 := funext fun y ↦ by simp [Φ, Fin.snoc_last]
        have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
          (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrFun hfn y)
      · have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (Φ y).ofLp k.castSucc) =
            fun y ↦ (f y).ofLp k := funext fun y ↦ by simp [Φ, Fin.snoc_castSucc]
        have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (f y).ofLp k) x :=
          (coordCLM m k).differentiableAt.comp x (hf x)
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrFun hfn y)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.differentiableAt.comp
      x h1
  ext x
  rw [mem_tangencyVariety_iff]
  change (∃ (lam : Fin m → ℝ) (μ : ℝ), (lam ≠ 0 ∨ μ ≠ 0) ∧
      ∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x + μ • x = 0) ↔
    ¬ Function.Surjective (fderiv ℝ Φ x)
  have hrange : LinearMap.range (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1))) ≠ ⊤ ↔
      ¬ Function.Surjective (fderiv ℝ Φ x) := by
    rw [ne_eq, LinearMap.range_eq_top]; rfl
  rw [← hrange]
  have horth : (LinearMap.range (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))))ᗮ ≠ ⊥ ↔
      LinearMap.range (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))) ≠ ⊤ := by
    rw [ne_eq, ne_eq, not_iff_not, Submodule.orthogonal_eq_bot_iff]
  rw [← horth]
  constructor
  · rintro ⟨lam, μ, hne, hsum⟩
    let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.snoc lam (μ / 2))
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rcases hne with hlam | hμ
      · exact hlam (funext fun i ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i.castSucc) h0
          simpa [w, Fin.snoc_castSucc] using this)
      · exact hμ (by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (Fin.last m)) h0
          simpa [w, Fin.snoc_last] using this)
    intro hbot
    apply hw_ne
    rw [← Submodule.mem_bot ℝ, ← hbot, Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (fderiv ℝ Φ x v).ofLp i.castSucc * star (w.ofLp i.castSucc) =
        lam i * inner ℝ (gradient (fun y ↦ f y i) x) v := fun i ↦ by
      have hcoord : (fderiv ℝ Φ x v) i.castSucc = inner ℝ (gradient (fun y ↦ f y i) x) v := by
        have hcomp : (fun y ↦ Φ y i.castSucc) = fun y ↦ f y i := funext fun y ↦ by
          simp [Φ, Fin.snoc_castSucc]
        rw [fderiv_apply_eq_inner_gradient (hΦ_diff x), hcomp]
      change (fderiv ℝ Φ x v) i.castSucc * (w i.castSucc) = _
      rw [hcoord, mul_comm]
      simp [w, Fin.snoc_castSucc]
    have hlast : (fderiv ℝ Φ x v).ofLp (Fin.last m) * star (w.ofLp (Fin.last m)) =
        (μ / 2) * inner ℝ ((2 : ℝ) • x) v := by
      have hcoord : (fderiv ℝ Φ x v) (Fin.last m) = inner ℝ ((2 : ℝ) • x) v := by
        have hcomp : (fun y ↦ Φ y (Fin.last m)) = fun y ↦ ‖y‖ ^ 2 := funext fun y ↦ by
          simp [Φ, Fin.snoc_last]
        rw [fderiv_apply_eq_inner_gradient (hΦ_diff x), hcomp, gradient_norm_sq]
      have hw_last : w.ofLp (Fin.last m) = μ / 2 :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (μ / 2) lam
      change ((fderiv ℝ Φ x v) (Fin.last m)) * w.ofLp (Fin.last m) = _
      rw [hcoord, mul_comm, hw_last]
    have hsum_inner : inner ℝ (∑ i : Fin m, lam i • gradient (fun y ↦ f y i) x + μ • x) v = 0 := by
      rw [hsum, inner_zero_left]
    rw [inner_add_left, sum_inner, inner_smul_left] at hsum_inner
    simp_rw [inner_smul_left] at hsum_inner
    calc ∑ i : Fin m, w.ofLp i.castSucc * star ((fderiv ℝ Φ x v).ofLp i.castSucc) +
          w.ofLp (Fin.last m) * star ((fderiv ℝ Φ x v).ofLp (Fin.last m))
        = ∑ i : Fin m, (fderiv ℝ Φ x v).ofLp i.castSucc * star (w.ofLp i.castSucc) +
          (fderiv ℝ Φ x v).ofLp (Fin.last m) * star (w.ofLp (Fin.last m)) := by
          simp only [star_trivial]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          · ring
      _ = ∑ i : Fin m, lam i * inner ℝ (gradient (fun y ↦ f y i) x) v +
          (μ / 2) * inner ℝ ((2 : ℝ) • x) v := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hcast i
      _ = ∑ i : Fin m, (starRingEnd ℝ) (lam i) * inner ℝ (gradient (fun y ↦ f y i) x) v +
          (starRingEnd ℝ) μ * inner ℝ x v := by
          rw [inner_smul_left]
          simp only [starRingEnd_apply, star_trivial]
          ring
      _ = 0 := hsum_inner
  · intro hne_bot
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    refine ⟨fun i ↦ w i.castSucc, 2 * w (Fin.last m), ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      apply hw_ne
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change w.ofLp (Fin.last m) = (0 : EuclideanSpace ℝ (Fin (m + 1))).ofLp (Fin.last m)
        simp only [PiLp.zero_apply]
        linarith [hzero.2]
      · exact congrFun hzero.1 i
    · refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_zero_left]
      have horth_v : inner ℝ (fderiv ℝ Φ x v) w = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ w).mp hw_orth _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc] at horth_v
      rw [inner_add_left, sum_inner]
      simp_rw [inner_smul_left]
      have hcast : ∀ i : Fin m, w i.castSucc * inner ℝ (gradient (fun y ↦ f y i) x) v =
          (fderiv ℝ Φ x v).ofLp i.castSucc * star (w.ofLp i.castSucc) := fun i ↦ by
        have hcoord : (fderiv ℝ Φ x v) i.castSucc = inner ℝ (gradient (fun y ↦ f y i) x) v := by
          have hcomp : (fun y ↦ Φ y i.castSucc) = fun y ↦ f y i := funext fun y ↦ by
            simp [Φ, Fin.snoc_castSucc]
          rw [fderiv_apply_eq_inner_gradient (hΦ_diff x), hcomp]
        change w i.castSucc * inner ℝ (gradient (fun y ↦ f y i) x) v =
          (fderiv ℝ Φ x v) i.castSucc * w i.castSucc
        rw [hcoord, mul_comm]
      have hlast : (2 * w (Fin.last m)) * inner ℝ x v =
          (fderiv ℝ Φ x v).ofLp (Fin.last m) * star (w.ofLp (Fin.last m)) := by
        have hcoord : (fderiv ℝ Φ x v) (Fin.last m) = inner ℝ ((2 : ℝ) • x) v := by
          have hcomp : (fun y ↦ Φ y (Fin.last m)) = fun y ↦ ‖y‖ ^ 2 := funext fun y ↦ by
            simp [Φ, Fin.snoc_last]
          rw [fderiv_apply_eq_inner_gradient (hΦ_diff x), hcomp, gradient_norm_sq]
        change (2 * w (Fin.last m)) * inner ℝ x v = (fderiv ℝ Φ x v) (Fin.last m) * w (Fin.last m)
        rw [hcoord, inner_smul_left, starRingEnd_apply, star_trivial]
        ring
      calc ∑ i : Fin m, (starRingEnd ℝ) (w.ofLp i.castSucc) *
            inner ℝ (gradient (fun y ↦ f y i) x) v +
          (starRingEnd ℝ) (2 * w.ofLp (Fin.last m)) * inner ℝ x v
          = ∑ i : Fin m, (fderiv ℝ Φ x v).ofLp i.castSucc * star (w.ofLp i.castSucc) +
            (fderiv ℝ Φ x v).ofLp (Fin.last m) * star (w.ofLp (Fin.last m)) := by
            simp only [starRingEnd_apply, star_trivial]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ hcast i
        _ = ∑ i : Fin m, w.ofLp i.castSucc * star ((fderiv ℝ Φ x v).ofLp i.castSucc) +
            w.ofLp (Fin.last m) * star ((fderiv ℝ Φ x v).ofLp (Fin.last m)) := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [star_trivial]
              ring
            · simp only [star_trivial]
              ring
        _ = 0 := horth_v

/-- For $m \ge 1$ and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $\dim T_\infty(f) \le m - 1$. -/
theorem IsPolynomialMap.euclidSemialgebraicDim_tangencyValuesAtInf_le
    (hf : IsPolynomialMap f) (hm : 1 ≤ m) :
    euclidSemialgebraicDim (tangencyValuesAtInf f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ WithLp.toLp 2 (Fin.snoc (f y).ofLp (‖y‖ ^ 2))
  have hΦ_poly : IsPolynomialMap Φ := hf.snoc_norm_sq
  have hS_sa : IsEuclidSemialgebraic (tangencyVariety f) := hf.isEuclidSemialgebraic_tangencyVariety
  have himg_sa : IsEuclidSemialgebraic (Φ '' tangencyVariety f) :=
    hΦ_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraic_image hS_sa
  have himg_int : _root_.interior (Φ '' tangencyVariety f) = ∅ := by
    rw [tangencyVariety_eq_criticalPoints_snoc_norm_sq hf.differentiable]
    have hsard := TauCeti.interior_image_criticalPoints_eq_empty (U := univ)
      (f := Φ) (n := ⊤) (fun x _ ↦ (hΦ_poly.contDiff (k := ⊤)).contDiffAt) le_top
    simpa [Set.univ_inter] using hsard
  have himg_dim : euclidSemialgebraicDim (Φ '' tangencyVariety f) < ((m + 1 : ℕ) : WithBot ℕ∞) :=
    himg_sa.euclidSemialgebraicDim_lt_iff_interior_eq_empty.mpr himg_int
  obtain ⟨P, hP_ne, hP_zero⟩ :=
    himg_sa.exists_ne_zero_polynomial_of_euclidSemialgebraicDim_lt himg_dim
  let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquivLast
  let P' : MvPolynomial (Option (Fin m)) ℝ := MvPolynomial.rename e P
  have hP'_ne : P' ≠ 0 := (MvPolynomial.rename_injective e e.injective).ne hP_ne
  let Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.optionEquivLeft ℝ (Fin m) P'
  have hQ_ne : Q ≠ 0 := (MvPolynomial.optionEquivLeft ℝ (Fin m)).injective.ne hP'_ne
  let a0 : MvPolynomial (Fin m) ℝ := Q.leadingCoeff
  have ha0_ne : a0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  let d : ℕ := Q.natDegree
  have hsub : tangencyValuesAtInf f ⊆
      {t : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval t.ofLp a0 = 0} := by
    intro t ht
    rw [mem_tangencyValuesAtInf_iff] at ht
    obtain ⟨x, hx_var, hx_norm, hx_f⟩ := ht
    have heval_Q : ∀ k : ℕ, Polynomial.eval (‖x k‖ ^ 2)
        (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q) = 0 := fun k ↦ by
      have hP_eval : MvPolynomial.eval (Φ (x k)).ofLp P = 0 :=
        hP_zero (Φ (x k)) ⟨x k, hx_var k, rfl⟩
      have h1 : MvPolynomial.eval
          (fun o : Option (Fin m) ↦ Option.elim o (‖x k‖ ^ 2) (f (x k)).ofLp) P' =
          MvPolynomial.eval (Φ (x k)).ofLp P := by
        rw [MvPolynomial.eval_rename]
        congr 2
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [e, finSuccEquivLast_last, Φ, Fin.snoc_last]
        · simp [e, finSuccEquivLast_castSucc, Φ, Fin.snoc_castSucc]
      rw [← hP_eval, ← h1, MvPolynomial.optionEquivLeft_elim_eval]
    have hcoeff_poly : ∀ q : MvPolynomial (Fin m) ℝ,
        IsPolynomialMap
          (fun y : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 ![MvPolynomial.eval y.ofLp q]) :=
      fun q ↦ ⟨![q], fun y i ↦ by fin_cases i; rfl⟩
    have hcoeff_tendsto : ∀ j : ℕ,
        Tendsto (fun k ↦ MvPolynomial.eval (f (x k)).ofLp (Q.coeff j)) atTop
          (𝓝 (MvPolynomial.eval t.ofLp (Q.coeff j))) := fun j ↦
      ((coordCLM 1 0).continuous.comp
        (hcoeff_poly (Q.coeff j)).continuous).continuousAt.tendsto.comp hx_f
    have hnorm_sq_atTop : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop atTop := by
      have hpow : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_id
      exact hpow.comp hx_norm
    have hdiv_tendsto : Tendsto (fun k ↦
        (Polynomial.eval (‖x k‖ ^ 2) (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q)) /
          (‖x k‖ ^ 2) ^ d) atTop (𝓝 (MvPolynomial.eval t.ofLp a0)) := by
      have hsum_eq : ∀ᶠ k in atTop,
          (Polynomial.eval (‖x k‖ ^ 2) (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q)) /
            (‖x k‖ ^ 2) ^ d =
          MvPolynomial.eval (f (x k)).ofLp a0 +
            ∑ j ∈ Finset.range d, MvPolynomial.eval (f (x k)).ofLp (Q.coeff j) *
              (‖x k‖ ^ 2) ^ (j : ℕ) / (‖x k‖ ^ 2) ^ d := by
        filter_upwards [hnorm_sq_atTop.eventually (eventually_gt_atTop 0)] with k hk
        have hdeg : (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q).natDegree ≤ d :=
          Polynomial.natDegree_map_le
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
          add_div, add_comm]
        congr 1
        · rw [Polynomial.coeff_map, mul_div_assoc, div_self (pow_ne_zero d hk.ne'), mul_one]
          rfl
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.coeff_map]
      have hterm0 : ∀ j ∈ Finset.range d,
          Tendsto (fun k ↦ MvPolynomial.eval (f (x k)).ofLp (Q.coeff j) *
            (‖x k‖ ^ 2) ^ j / (‖x k‖ ^ 2) ^ d) atTop (𝓝 0) := fun j hj ↦ by
        have hjd : j < d := Finset.mem_range.mp hj
        have hpow_div : ∀ᶠ k in atTop,
            MvPolynomial.eval (f (x k)).ofLp (Q.coeff j) * (‖x k‖ ^ 2) ^ j / (‖x k‖ ^ 2) ^ d =
              MvPolynomial.eval (f (x k)).ofLp (Q.coeff j) / (‖x k‖ ^ 2) ^ (d - j) := by
          filter_upwards [hnorm_sq_atTop.eventually (eventually_gt_atTop 0)] with k hk
          have hk0 : ‖x k‖ ^ 2 ≠ 0 := hk.ne'
          have hsub : j + (d - j) = d := Nat.add_sub_of_le hjd.le
          have hpow : (‖x k‖ ^ 2) ^ d = (‖x k‖ ^ 2) ^ j * (‖x k‖ ^ 2) ^ (d - j) := by
            rw [← pow_add, hsub]
          rw [hpow]
          field_simp [hk0]
        have hpow_top : Tendsto (fun k ↦ (‖x k‖ ^ 2) ^ (d - j)) atTop atTop :=
          (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hjd)).comp hnorm_sq_atTop
        exact ((hcoeff_tendsto j).div_atTop hpow_top).congr' (EventuallyEq.symm hpow_div)
      have hsum0 : Tendsto (fun k ↦ ∑ j ∈ Finset.range d,
          MvPolynomial.eval (f (x k)).ofLp (Q.coeff j) * (‖x k‖ ^ 2) ^ j / (‖x k‖ ^ 2) ^ d)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range d) hterm0
      have ha0_eq : Q.coeff d = a0 := rfl
      have htot := (ha0_eq ▸ hcoeff_tendsto d).add hsum0
      simpa using htot.congr' (EventuallyEq.symm hsum_eq)
    have h0_tendsto : Tendsto (fun k ↦
        (Polynomial.eval (‖x k‖ ^ 2) (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q)) /
          (‖x k‖ ^ 2) ^ d) atTop (𝓝 0) := by
      have hzero : (fun k ↦ (Polynomial.eval (‖x k‖ ^ 2)
          (Polynomial.map (MvPolynomial.eval (f (x k)).ofLp) Q)) / (‖x k‖ ^ 2) ^ d) =
          fun _ ↦ (0 : ℝ) := funext fun k ↦ by
        rw [heval_Q k, zero_div]
      rw [hzero]
      exact tendsto_const_nhds
    change MvPolynomial.eval t.ofLp a0 = 0
    exact (tendsto_nhds_unique hdiv_tendsto h0_tendsto)
  exact (euclidSemialgebraicDim_mono hsub).trans
    (euclidSemialgebraicDim_zeroLocus_le_pred hm ha0_ne)

/-- For $m \ge 1$ and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $T_\infty(f)$ is a closed semi-algebraic set of
dimension at most $m - 1$. -/
theorem proposition_3_1 (hf : IsPolynomialMap f) (hm : 1 ≤ m) :
    IsClosed (tangencyValuesAtInf f) ∧ IsEuclidSemialgebraic (tangencyValuesAtInf f) ∧
      euclidSemialgebraicDim (tangencyValuesAtInf f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
  ⟨isClosed_tangencyValuesAtInf f, hf.isEuclidSemialgebraic_tangencyValuesAtInf,
    hf.euclidSemialgebraicDim_tangencyValuesAtInf_le hm⟩

end Prop31AndTheorem31

/-! ### 5. Theorem 3.1: Pareto Values, Critical Values, and Dimension Bounds -/

section Theorem31

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$, the set of critical values
$K_0(f)$ is semi-algebraic. -/
theorem IsPolynomialMap.isEuclidSemialgebraic_criticalValues (hf : IsPolynomialMap f) :
    IsEuclidSemialgebraic (criticalValues f) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {(0 : EuclideanSpace ℝ (Fin m))}ᶜ
  have hS : IsEuclidSemialgebraic S := by
    have h0 : IsEuclidSemialgebraic ({(0 : EuclideanSpace ℝ (Fin m))} :
        Set (EuclideanSpace ℝ (Fin m))) := by
      rw [isEuclidSemialgebraic_iff]
      convert TauCeti.IsSemialgebraic.iInter fun i : Fin m ↦
        TauCeti.isSemialgebraic_eval_eq (X i) (0 : MvPolynomial (Fin m) ℝ) using 1
      ext u; simp [WithLp.ext_iff, funext_iff]
    exact h0.compl
  let G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i x ↦ gradient (fun y ↦ f y i) x
  have hG : ∀ i, IsPolynomialMap (G i) := fun i ↦ hf.isPolynomialMap_gradient i
  let crit : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ Function.Surjective (fderiv ℝ f x)}
  have hcrit_eq : crit = {x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) |
      ∃ w ∈ S, (x, w) ∈ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        ∑ i : Fin m, p.2 i • G i p.1 = 0}} := by
    ext x
    simp only [crit, mem_ofPred_eq, mem_univ, true_and, S, mem_compl_iff, mem_singleton_iff]
    have hrange : LinearMap.range (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m)) ≠ ⊤ ↔ ¬ Function.Surjective (fderiv ℝ f x) := by
      rw [ne_eq, LinearMap.range_eq_top]; rfl
    have horth : (LinearMap.range (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m)))ᗮ ≠ ⊥ ↔
        LinearMap.range (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m)) ≠ ⊤ := by
      rw [ne_eq, ne_eq, not_iff_not, Submodule.orthogonal_eq_bot_iff]
    rw [← hrange, ← horth]
    constructor
    · intro hne_bot
      obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      refine ⟨w, hw_ne, ext_inner_right ℝ fun v ↦ ?_⟩
      rw [inner_zero_left, sum_inner]
      simp_rw [inner_smul_left]
      have horth_v : inner ℝ (fderiv ℝ f x v) w = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ w).mp hw_orth _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth_v
      have hterm : ∀ i : Fin m,
          w i * inner ℝ (G i x) v = (fderiv ℝ f x v).ofLp i * star (w.ofLp i) :=
        fun i ↦ by
          have hc := fderiv_apply_eq_inner_gradient (hf.differentiable x) v i
          change w i * inner ℝ (G i x) v = (fderiv ℝ f x v) i * w i
          rw [← hc, mul_comm]
      calc ∑ i : Fin m, w i * inner ℝ (G i x) v
          = ∑ i : Fin m, (fderiv ℝ f x v).ofLp i * star (w.ofLp i) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ i : Fin m, w.ofLp i * star ((fderiv ℝ f x v).ofLp i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [mul_comm]
        _ = 0 := horth_v
    · rintro ⟨w, hw_ne, hsum⟩ hbot
      apply hw_ne
      rw [← Submodule.mem_bot ℝ, ← hbot, Submodule.mem_orthogonal']
      rintro _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm : ∀ i : Fin m,
          (fderiv ℝ f x v).ofLp i * star (w.ofLp i) = w i * inner ℝ (G i x) v :=
        fun i ↦ by
          have hc := fderiv_apply_eq_inner_gradient (hf.differentiable x) v i
          change (fderiv ℝ f x v) i * w i = w i * inner ℝ (G i x) v
          rw [← hc, mul_comm]
      have hsum_inner : inner ℝ (∑ i : Fin m, w i • G i x) v = 0 := by rw [hsum, inner_zero_left]
      rw [sum_inner] at hsum_inner
      calc ∑ i : Fin m, (fderiv ℝ f x v).ofLp i * star (w.ofLp i)
          = ∑ i : Fin m, w i * inner ℝ (G i x) v :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = 0 := by simpa [inner_smul_left] using hsum_inner
  have hzero : IsEuclidProdSemialgebraic
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        ∑ i : Fin m, p.2 i • G i p.1 = 0} := by
    choose p hp using fun i ↦ hG i
    let P : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n) := fun z ↦
      ∑ i : Fin m, (z.ofLp (Fin.natAdd n i)) •
        G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))
    let q : Fin n → MvPolynomial (Fin (n + m)) ℝ := fun j ↦
      ∑ i : Fin m, X (Fin.natAdd n i) * MvPolynomial.rename (Fin.castAdd m) (p i j)
    have hP_poly : IsPolynomialMap P := ⟨q, fun z j ↦ by
      simp only [P, q, map_sum, map_mul, eval_X, eval_rename]
      have hcoord : (∑ i : Fin m, (z.ofLp (Fin.natAdd n i)) •
          G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))) j =
        ∑ i : Fin m, ((z.ofLp (Fin.natAdd n i)) •
          G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))) j := by
        have hm := map_sum (coordCLM n j)
          (fun i : Fin m ↦ (z.ofLp (Fin.natAdd n i)) •
            G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))) Finset.univ
        exact hm
      change (∑ i : Fin m, (z.ofLp (Fin.natAdd n i)) •
          G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))) j = _
      rw [hcoord]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change z.ofLp (Fin.natAdd n i) *
          (G i (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m))).ofLp j = _
      rw [hp i]⟩
    have h0 : IsEuclidSemialgebraic ({(0 : EuclideanSpace ℝ (Fin n))} :
        Set (EuclideanSpace ℝ (Fin n))) := by
      rw [isEuclidSemialgebraic_iff]
      convert TauCeti.IsSemialgebraic.iInter fun j : Fin n ↦
        TauCeti.isSemialgebraic_eval_eq (X j) (0 : MvPolynomial (Fin n) ℝ) using 1
      ext u; simp [WithLp.ext_iff, funext_iff]
    have hpre := hP_poly.isEuclidSemialgebraicMap.isEuclidSemialgebraic_preimage h0
    rw [isEuclidProdSemialgebraic_iff_sum]
    rw [isEuclidSemialgebraic_iff,
      ← TauCeti.isSemialgebraic_preimage_comp_equiv
        (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm] at hpre
    convert hpre using 1
    ext w
    simp only [mem_preimage, mem_ofPred_eq]
    have h1 : w ∘ Sum.inl = (w ∘ finSumFinEquiv.symm) ∘ Fin.castAdd m := by ext i; simp
    have h2 : w ∘ Sum.inr = (w ∘ finSumFinEquiv.symm) ∘ Fin.natAdd n := by ext j; simp
    refine iff_of_eq (congrArg (· = 0) ?_)
    dsimp only [P]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (· • G i (WithLp.toLp 2 (w ∘ Sum.inl))) (congrFun h2 i)
  have hcrit_sa : IsEuclidSemialgebraic crit := by
    rw [hcrit_eq]
    exact isEuclidSemialgebraic_setOf_exists isEuclidSemialgebraic_univ hS hzero
  rw [criticalValues_eq_image]
  exact hf.isEuclidSemialgebraicMap.isEuclidSemialgebraic_image hcrit_sa

/-- For $m \ge 1$ and any polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$,
$\dim K_0(f) \le m - 1$ by Sard's theorem. -/
theorem IsPolynomialMap.euclidSemialgebraicDim_criticalValues_le
    (hf : IsPolynomialMap f) (hm : 1 ≤ m) :
    euclidSemialgebraicDim (criticalValues f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  rw [euclidSemialgebraicDim_le_pred_iff_lt hm,
    hf.isEuclidSemialgebraic_criticalValues.euclidSemialgebraicDim_lt_iff_interior_eq_empty,
    criticalValues_eq_image]
  have hsard := TauCeti.interior_image_criticalPoints_eq_empty (U := univ) (f := f) (n := ⊤)
    (fun x _ ↦ (hf.contDiff (k := ⊤)).contDiffAt) le_top
  simpa [Set.univ_inter] using hsard

/-- For any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$, $\mathrm{val}^w(\mathrm{VP}) \subseteq
K_0(f) \cup T_\infty(f)$. -/
theorem IsPolynomialMap.weakParetoValues_subset_criticalValues_union_tangencyValuesAtInf
    (hf : IsPolynomialMap f) :
    weakParetoValues f ⊆ criticalValues f ∪ tangencyValuesAtInf f := by
  intro t ht
  rw [mem_weakParetoValues_iff_forall_lt] at ht
  obtain ⟨ht_cl, ht_min⟩ := ht
  by_cases hmem : t ∈ Set.range f
  · left
    rw [mem_criticalValues_iff, isRegularValue_iff]
    intro hreg
    obtain ⟨xStar, rfl⟩ := hmem
    have hsurj := hreg xStar rfl
    let negOne : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ -1)
    obtain ⟨v, hv⟩ := hsurj negOne
    have hderiv_coord : ∀ i : Fin m,
        HasDerivAt (fun s : ℝ ↦ f (xStar + s • v) i) (-1) 0 := fun i ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
      have hfd : HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • v) := by
        simpa using (hf.differentiable xStar).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 hline
      have hcoord := (coordCLM m i).hasFDerivAt.comp_hasDerivAt 0 hcomp
      convert hcoord using 1
      · rfl
      · simp only [coordCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          hv, negOne]
        rfl
    have hlt_all : ∀ i : Fin m, ∀ᶠ s : ℝ in 𝓝[>] 0, f (xStar + s • v) i < f xStar i := fun i ↦ by
      have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * (f (xStar + s • v) i - f xStar i)) (𝓝[>] 0)
          (𝓝 (-1 : ℝ)) := by
        have ht1 : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (xStar + s • v) i - f xStar i)) (𝓝[≠] 0)
            (𝓝 (-1 : ℝ)) := by
          simpa using hasDerivAt_iff_tendsto_slope_zero.mp (hderiv_coord i)
        have hsub : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 :=
          nhdsWithin_mono 0 fun s (hs : 0 < s) ↦ hs.ne'
        simpa [smul_eq_mul] using ht1.mono_left hsub
      filter_upwards [hslope.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
        self_mem_nhdsWithin] with s hs_neg (hs_pos : 0 < s)
      have hmul := mul_neg_of_pos_of_neg hs_pos hs_neg
      rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
      linarith
    obtain ⟨s, hs_lt⟩ := (Filter.eventually_all.mpr hlt_all).exists
    exact ht_min (xStar + s • v) hs_lt
  · right
    have hseq : ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 t) := by
      have hstep : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
          dist (f x) t < 1 / (k + 1 : ℝ) := fun k ↦ by
        obtain ⟨y, ⟨x, rfl⟩, hy⟩ :=
          Metric.mem_closure_iff.mp ht_cl (1 / (k + 1 : ℝ)) (by positivity)
        rw [dist_comm] at hy
        exact ⟨x, hy⟩
      choose x hx using hstep
      refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop K] with k hk
      have hcast : (K + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      exact (hx k).trans_le ((one_div_le_one_div_of_le (by positivity) hcast).trans hK.le)
    obtain ⟨x, hx_lim⟩ := hseq
    have hx_norm : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
      by_contra hnot
      rw [tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨B, hB⟩ := hnot
      have hfreq :
          ∃ᶠ k in atTop, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max B 0) :=
        hB.mono fun k hk ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hk.le.trans (le_max_left B 0)
      obtain ⟨xStar, -, φ, hφ, hφ_lim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max B 0)).tendsto_subseq' hfreq
      have hf_lim : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (f xStar)) :=
        hf.continuous.continuousAt.tendsto.comp hφ_lim
      have heq : f xStar = t := tendsto_nhds_unique hf_lim (hx_lim.comp hφ.tendsto_atTop)
      exact hmem ⟨xStar, heq⟩
    have hnorm_pos : ∀ᶠ k in atTop, 0 < ‖x k‖ := hx_norm.eventually (eventually_gt_atTop 0)
    have hmin_sphere : ∀ k : ℕ, 0 < ‖x k‖ →
        ∃ y : EuclideanSpace ℝ (Fin n),
          ‖y‖ = ‖x k‖ ∧ ‖f y - t‖ ^ 2 ≤ ‖f (x k) - t‖ ^ 2 ∧ y ∈ tangencyVariety f := by
      intro k hk_pos
      let r : ℝ := ‖x k‖
      let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 r
      have hS_compact : IsCompact S := isCompact_sphere 0 r
      let φObj : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖f y - t‖ ^ 2 / 2
      have hφ_cont : Continuous φObj :=
        ((hf.continuous.sub continuous_const).norm.pow 2).div_const 2
      have hxk_S : x k ∈ S := by simp [S, r]
      obtain ⟨y, hy_S, hy_min⟩ := hS_compact.exists_isMinOn ⟨x k, hxk_S⟩ hφ_cont.continuousOn
      have hy_norm : ‖y‖ = r := by simpa [S] using hy_S
      have hy_le : ‖f y - t‖ ^ 2 ≤ ‖f (x k) - t‖ ^ 2 := by
        have h := hy_min hxk_S
        dsimp [φObj] at h
        linarith
      have hgrad_obj : HasGradientAt φObj
          (∑ i : Fin m, (f y i - t i) • gradient (fun z ↦ f z i) y) y := by
        have hf_sub : HasFDerivAt (fun z ↦ f z - t) (fderiv ℝ f y) y :=
          (hf.differentiable y).hasFDerivAt.sub_const t
        have hnorm2 : HasFDerivAt (fun z ↦ ‖f z - t‖ ^ 2)
            ((2 • innerSL ℝ (f y - t)).comp (fderiv ℝ f y)) y := by
          have h := (hasStrictFDerivAt_norm_sq (f y - t)).hasFDerivAt.comp y hf_sub
          simpa [Function.comp_def] using h
        have hdiv : HasFDerivAt φObj
            ((2⁻¹ : ℝ) • ((2 • innerSL ℝ (f y - t)).comp (fderiv ℝ f y))) y := by
          have := hnorm2.const_mul (2⁻¹ : ℝ)
          convert this using 1
          ext z
          simp [φObj, div_eq_inv_mul]
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hdiv using 1
        ext v
        simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
          sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
        have hlhs :
            ∑ i : Fin m, (f y i - t i) * inner ℝ (gradient (fun z ↦ f z i) y) v =
              ∑ i : Fin m, (f y i - t i) * (fderiv ℝ f y v) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← fderiv_apply_eq_inner_gradient (hf.differentiable y) v i]
        have hrhs : inner ℝ (f y - t) (fderiv ℝ f y v) =
            ∑ i : Fin m, (f y i - t i) * (fderiv ℝ f y v) i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [star_trivial, PiLp.sub_apply]
          ring
        rw [hlhs, hrhs]
        ring
      let gradPhi : EuclideanSpace ℝ (Fin n) :=
        ∑ i : Fin m, (f y i - t i) • gradient (fun z ↦ f z i) y
      have horth_vanish : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ y v = 0 →
          inner ℝ gradPhi v = 0 := by
        intro v hv
        let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (r / ‖y + s • v‖) • (y + s • v)
        have hnorm_γ0 : ‖y + (0 : ℝ) • v‖ = r := by simpa [zero_smul, add_zero] using hy_norm
        have hγ_sphere : ∀ᶠ s : ℝ in 𝓝 0, γ s ∈ S := by
          have hcont_norm : Continuous fun s : ℝ ↦ ‖y + s • v‖ :=
            (continuous_const.add (continuous_id.smul continuous_const)).norm
          have hpos0 : 0 < ‖y + (0 : ℝ) • v‖ := by
            rw [hnorm_γ0]; exact hk_pos
          filter_upwards [hcont_norm.continuousAt.eventually (Ioi_mem_nhds hpos0)] with s hs
          change dist (γ s) 0 = r
          dsimp only [γ]
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hk_pos.le hs.le),
            div_mul_cancel₀ _ hs.ne']
        have hγ_deriv : HasDerivAt γ v 0 := by
          have hvy : inner ℝ v y = 0 := by rw [real_inner_comm]; exact hv
          have hnormsq_v : ∀ s : ℝ, ‖y + s • v‖ ^ 2 = r ^ 2 + s ^ 2 * ‖v‖ ^ 2 := fun s ↦ by
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              hv, hvy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy_norm]
            simp only [starRingEnd_apply, star_trivial]
            ring
          have hscale_deriv : HasDerivAt (fun s : ℝ ↦ r / ‖y + s • v‖) 0 0 := by
            have hsqrt_eq : (fun s : ℝ ↦ ‖y + s • v‖) = fun s ↦ √(r ^ 2 + s ^ 2 * ‖v‖ ^ 2) :=
              funext fun s ↦ by rw [← hnormsq_v s, Real.sqrt_sq (norm_nonneg _)]
            have hrad : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2 * ‖v‖ ^ 2) 0 0 := by
              have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add (r ^ 2)
              simpa using this
            have hsqrt_d : HasDerivAt (fun s : ℝ ↦ ‖y + s • v‖) 0 0 := by
              rw [hsqrt_eq]
              have hr2 : r ^ 2 + 0 ^ 2 * ‖v‖ ^ 2 ≠ 0 := by positivity
              have hcomp := (Real.hasDerivAt_sqrt hr2).comp 0 hrad
              simpa [Function.comp_def] using hcomp
            have hne0 : ‖y + (0 : ℝ) • v‖ ≠ 0 := by
              rw [hnorm_γ0]; exact hk_pos.ne'
            have hdiv := (hasDerivAt_const 0 r).div hsqrt_d hne0
            convert hdiv using 1
            ring
          have hvec_deriv : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
          have hsmul := hscale_deriv.smul hvec_deriv
          convert hsmul using 1
          rw [hnorm_γ0, div_self hk_pos.ne', one_smul, zero_smul, add_zero]
        have hγ0 : γ 0 = y := by
          dsimp [γ]
          rw [zero_smul, add_zero, hy_norm, div_self hk_pos.ne', one_smul]
        have hmin_comp : IsLocalMin (φObj ∘ γ) 0 := by
          refine hγ_sphere.mono fun s hs ↦ ?_
          change φObj (γ 0) ≤ φObj (γ s)
          rw [hγ0]
          exact hy_min hs
        have hcomp_d : HasDerivAt (φObj ∘ γ) (inner ℝ gradPhi v) 0 := by
          have hgrad_γ0 : HasFDerivAt φObj (InnerProductSpace.toDual ℝ _ gradPhi) (γ 0) := by
            rw [hγ0]; exact hgrad_obj.hasFDerivAt
          have h := hgrad_γ0.comp_hasDerivAt 0 hγ_deriv
          simpa [InnerProductSpace.toDual_apply_apply] using h
        exact hmin_comp.hasDerivAt_eq_zero hcomp_d
      let μ : ℝ := -(inner ℝ gradPhi y / r ^ 2)
      have horth_all : gradPhi + μ • y = 0 := by
        refine ext_inner_right ℝ fun u ↦ ?_
        rw [inner_zero_left]
        let c : ℝ := inner ℝ y u / r ^ 2
        let v : EuclideanSpace ℝ (Fin n) := u - c • y
        have hv : inner ℝ y v = 0 := by
          dsimp [v, c]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy_norm]
          have hr0 : r ≠ 0 := hk_pos.ne'
          field_simp [hr0]
          ring
        have hu_eq : u = v + c • y := by simp [v]
        rw [hu_eq, inner_add_right, inner_add_left, horth_vanish v hv, zero_add,
          inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hy_norm]
        simp only [starRingEnd_apply, star_trivial, hv, mul_zero, zero_add]
        dsimp [μ, c]
        have hr0 : r ≠ 0 := hk_pos.ne'
        field_simp [hr0]
        ring
      have hne_lam : (fun i ↦ f y i - t i) ≠ 0 := fun h0 ↦ by
        apply hmem
        refine ⟨y, ?_⟩
        ext i
        exact sub_eq_zero.mp (congrFun h0 i)
      exact ⟨y, hy_norm, hy_le, fun i ↦ f y i - t i, μ, Or.inl hne_lam, horth_all⟩
    obtain ⟨K₀, hK₀⟩ := hnorm_pos.exists_forall_of_atTop
    let pick : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      Classical.choose (hmin_sphere (k + K₀) (hK₀ (k + K₀) (Nat.le_add_left K₀ k)))
    have hpick_spec : ∀ k,
        ‖pick k‖ = ‖x (k + K₀)‖ ∧ ‖f (pick k) - t‖ ^ 2 ≤ ‖f (x (k + K₀)) - t‖ ^ 2 ∧
          pick k ∈ tangencyVariety f :=
      fun k ↦ Classical.choose_spec (hmin_sphere (k + K₀) (hK₀ (k + K₀) (Nat.le_add_left K₀ k)))
    refine ⟨pick, fun k ↦ (hpick_spec k).2.2, ?_, ?_⟩
    · refine (hx_norm.comp (tendsto_add_atTop_nat K₀)).congr fun k ↦ ((hpick_spec k).1).symm
    · have hf_dist : Tendsto (fun k ↦ ‖f (pick k) - t‖ ^ 2) atTop (𝓝 0) := by
        have hx_dist : Tendsto (fun k ↦ ‖f (x (k + K₀)) - t‖ ^ 2) atTop (𝓝 0) := by
          have hsub0 : Tendsto (fun k ↦ f (x (k + K₀)) - t) atTop (𝓝 (t - t)) :=
            (hx_lim.comp (tendsto_add_atTop_nat K₀)).sub tendsto_const_nhds
          rw [sub_self] at hsub0
          simpa using (hsub0.norm).pow 2
        exact squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (hpick_spec k).2.1) hx_dist
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm0 : Tendsto (fun k ↦ ‖f (pick k) - t‖) atTop (𝓝 0) := by
        have hsqrt := hf_dist.sqrt
        simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
      exact hnorm0

/-- For $m \ge 1$ and any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$,
$\mathrm{val}(\mathrm{VP}) \subseteq \mathrm{val}^w(\mathrm{VP}) \subseteq
K_0(f) \cup T_\infty(f)$, and both $\mathrm{val}(\mathrm{VP})$ and $\mathrm{val}^w(\mathrm{VP})$
are semi-algebraic sets of dimension at most $m - 1$. -/
theorem theorem_3_1 (hf : IsPolynomialMap f) (hm : 1 ≤ m) :
    paretoValues f ⊆ weakParetoValues f ∧
      weakParetoValues f ⊆ criticalValues f ∪ tangencyValuesAtInf f ∧
      IsEuclidSemialgebraic (paretoValues f) ∧
      IsEuclidSemialgebraic (weakParetoValues f) ∧
      euclidSemialgebraicDim (paretoValues f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) ∧
      euclidSemialgebraicDim (weakParetoValues f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  have h1 : paretoValues f ⊆ weakParetoValues f := paretoValues_subset_weakParetoValues hm f
  have h2 : weakParetoValues f ⊆ criticalValues f ∪ tangencyValuesAtInf f :=
    hf.weakParetoValues_subset_criticalValues_union_tangencyValuesAtInf
  have h3 : IsEuclidSemialgebraic (paretoValues f) :=
    hf.isEuclidSemialgebraicMap.isEuclidSemialgebraic_paretoValues
  have h4 : IsEuclidSemialgebraic (weakParetoValues f) :=
    hf.isEuclidSemialgebraicMap.isEuclidSemialgebraic_weakParetoValues
  have hK_sa := hf.isEuclidSemialgebraic_criticalValues
  have hK_dim := hf.euclidSemialgebraicDim_criticalValues_le hm
  have hT_dim := hf.euclidSemialgebraicDim_tangencyValuesAtInf_le hm
  have hunion_dim :
      euclidSemialgebraicDim (criticalValues f ∪ tangencyValuesAtInf f) ≤
        ((m - 1 : ℕ) : WithBot ℕ∞) := by
    rw [hK_sa.euclidSemialgebraicDim_union (tangencyValuesAtInf f)]
    exact max_le hK_dim hT_dim
  have hweak_dim :
      euclidSemialgebraicDim (weakParetoValues f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
    (euclidSemialgebraicDim_mono h2).trans hunion_dim
  have hpareto_dim :
      euclidSemialgebraicDim (paretoValues f) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) :=
    (euclidSemialgebraicDim_mono h1).trans hweak_dim
  exact ⟨h1, h2, h3, h4, hpareto_dim, hweak_dim⟩

end Theorem31

end Papers.arxiv_1611_07108

