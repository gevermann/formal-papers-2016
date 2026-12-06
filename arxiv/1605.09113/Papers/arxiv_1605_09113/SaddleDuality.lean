module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Feng Pang and Yuping Duan,
   "Primal-dual method to the minimized surface regularization for image restoration",
   arXiv:1605.09113v1 (Image_restoration_by_Pang_.tex), https://arxiv.org/abs/1605.09113v1.
   Original paper copyright (c) 2016 Zhi-Feng Pang and Yuping Duan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import Papers.arxiv_1605_09113.DiscreteOperators

import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Discrete Smoothed-TV Conjugate Duality and Saddle-Point Formulation

Section 2 (convex conjugation `(5)`, discrete variational model `(6)`, primal–dual saddle-point
reformulation `(7)`, and unconditional existence of global minimizers) of Zhi-Feng Pang and Yuping
Duan, *"Primal-dual method to the minimized surface regularization for image restoration"*
(`arXiv:1605.09113v1`, `Image_restoration_by_Pang_.tex`,
lines 260–315):

1. **Separable smoothed-TV conjugate duality `(5)`**:
   - Connection between the convex conjugation formula `(5)` (`TauCeti.fenchelConjugate`),
     the vector smoothed-norm supremum
     $\sqrt{\alpha + |t|_2^2} = \sup_{|s|_2 \le 1} \{\langle t, s \rangle +
     \sqrt{\alpha(1 - |s|_2^2)}\}$ (`Optimization.smoothedNorm_eq_sSup_closedBall`), the discrete
     smoothed-TV functional $G_\alpha(\mathbf{w}) = \sum_{q} \sqrt{\alpha + \|\mathbf{w}_q\|_2^2}$
     (`Papers.arxiv_1605_09113.discreteSmoothedTV`), and its exact extended-real Fenchel conjugate
     $G_\alpha^*(\mathbf{p}) = \sum_q \nu_\alpha^\sharp(\mathbf{p}_q)$
     (`Papers.arxiv_1605_09113.discreteSmoothedTVDual`,
     `Papers.arxiv_1605_09113.fenchelConjugate_discreteSmoothedTV`).
2. **Discrete variational model `(6)` and primal–dual saddle problem `(7)`**:
   - Exact equivalence between the discrete minimized-surface restoration problem `(6)`
     (`Papers.arxiv_1605_09113.discreteRestorationEnergy`) and the dual supremum of the saddle
     Lagrangian `(7)` (`Papers.arxiv_1605_09113.discreteSaddleLagrangian`,
     `Papers.arxiv_1605_09113.discreteRestorationEnergy_eq_sSup_saddle`), together with the exact
     subdifferential formula $\partial F(u) = \{\lambda K_k^*(K_k u - f)\}$
     (`Papers.arxiv_1605_09113.subdifferential_discreteDataFidelityEReal`).
3. **Unconditional existence of global minimizers and KKT saddle bridge**:
   - Unconditional attainment of a global minimizer
     (`Papers.arxiv_1605_09113.exists_discrete_minimizer`) for every $N \in \mathbb{N}$,
     $\alpha \ge 0$, $\lambda > 0$, periodic blur kernel $k$ (covering both $\sum_q k_q \ne 0$ and
     $\sum_q k_q = 0$ via orthogonal projection onto $\ker(\nabla)$ and $(\ker(\nabla))^\perp$),
     and observed image $f \in X$.
   - Bridge between zeros of `Optimization.chambollePockKKTOp` and
     `Papers.arxiv_1605_09113.IsDiscreteSaddlePoint`
     (`Papers.arxiv_1605_09113.isDiscreteSaddlePoint_of_mem_zeroSet_kkt`).

## Main declarations

* `Papers.arxiv_1605_09113.discreteSmoothedTV`, `Papers.arxiv_1605_09113.discreteSmoothedTVDual`,
  `Papers.arxiv_1605_09113.fenchelConjugate_discreteSmoothedTV`,
  `Papers.arxiv_1605_09113.regularity_discreteSmoothedTVDual`
* `Papers.arxiv_1605_09113.discreteDataFidelity`,
  `Papers.arxiv_1605_09113.discreteDataFidelityEReal`,
  `Papers.arxiv_1605_09113.subdifferential_discreteDataFidelityEReal`,
  `Papers.arxiv_1605_09113.discreteRestorationEnergy`,
  `Papers.arxiv_1605_09113.discreteSaddleLagrangian`,
  `Papers.arxiv_1605_09113.IsDiscreteSaddlePoint`,
  `Papers.arxiv_1605_09113.discreteRestorationEnergy_eq_sSup_saddle`
* `Papers.arxiv_1605_09113.discreteGrad_eq_zero_iff_const`,
  `Papers.arxiv_1605_09113.exists_discrete_minimizer`,
  `Papers.arxiv_1605_09113.isDiscreteSaddlePoint_of_mem_zeroSet_kkt`

## Source correspondence

* Equation `(5)` and 1D/2D smoothed-norm conjugate (lines 261–308):
  `Optimization.fenchelConjugate_smoothedNorm_eq`, `Optimization.smoothedNorm_eq_sSup_closedBall`,
  `Papers.arxiv_1605_09113.fenchelConjugate_discreteSmoothedTV`.
* Equations `(6)` and `(7)` (lines 301–315):
  `Papers.arxiv_1605_09113.discreteRestorationEnergy`,
  `Papers.arxiv_1605_09113.discreteSaddleLagrangian`,
  `Papers.arxiv_1605_09113.IsDiscreteSaddlePoint`,
  `Papers.arxiv_1605_09113.discreteRestorationEnergy_eq_sSup_saddle`,
  `Papers.arxiv_1605_09113.exists_discrete_minimizer`.

## Formalization notes

Equations `(6)` (line 303) and `(7)` (line 311) write the Euclidean norm
$\|\sqrt{\alpha + |\nabla u|^2}\|_X$ and $\|\sqrt{\alpha(1 - |\mathbf{p}|^2)}\|_X$ in place of
the $\ell_1$ pixel sum $\sum_{i,j} \sqrt{\alpha + |\nabla u_{i,j}|^2}$ and
$\sum_{i,j} \sqrt{\alpha(1 - |\mathbf{p}_{i,j}|^2)}$ (and `(6)` omits the factor
$\frac{\lambda}{2}$ present in `(4)`, `(7)`, and `(8)`). The intended $\ell_1$ pixel sums are
formalized here (`Papers.arxiv_1605_09113.discreteRestorationEnergy`,
`Papers.arxiv_1605_09113.discreteSaddleLagrangian`), while the discrepancy for the literal
$\|\cdot\|_X$ expression is established in
`Papers.arxiv_1605_09113.literal_eq22_norm_ne_saddle_sup_counterexample` in
`Papers/arxiv_1605_09113/PrimalDual.lean` and documented in `README.md#formalization-notes`.
-/

public section

open Bornology Optimization Set VariationalAnalysis
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_1605_09113

/-! ### 1. Separable Discrete Smoothed-TV Potential and Exact Fenchel Conjugate -/

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  have hsub : ∀ t : Finset ι, (∀ i ∈ t, f i ≠ ⊥) → ∑ i ∈ t, f i ≠ ⊥ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      intro h0
      rcases EReal.add_eq_bot_iff.mp h0 with h1 | h2
      · exact ht a (Finset.mem_insert_self a t) h1
      · exact ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)) h2
  rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s), htop]
  exact EReal.top_add_of_ne_bot (hsub _ fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

/-- Discrete smoothed total-variation functional on `GradFieldSpace N`:
$$G_\alpha(\mathbf{w}) = \sum_{q \in \mathrm{Grid2D}\,N} \sqrt{\alpha + \|\mathbf{w}_q\|_2^2}.$$ -/
noncomputable def discreteSmoothedTV {N : ℕ} (α : ℝ) (w : GradFieldSpace N) : ℝ :=
  ∑ q : Grid2D N, smoothedNorm α (w.ofLp q)

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteSmoothedTV`. -/
theorem discreteSmoothedTV_def {N : ℕ} (α : ℝ) (w : GradFieldSpace N) :
    discreteSmoothedTV α w = ∑ q : Grid2D N, smoothedNorm α (w.ofLp q) := by rfl

@[simp, grind =]
theorem discreteSmoothedTV_zero_alpha {N : ℕ} (w : GradFieldSpace N) :
    discreteSmoothedTV 0 w = ∑ q : Grid2D N, ‖w.ofLp q‖ := by
  rw [discreteSmoothedTV_def]
  exact Finset.sum_congr rfl fun q _ ↦ smoothedNorm_zero_alpha (w.ofLp q)

/-- Nonnegativity of `discreteSmoothedTV`. -/
theorem discreteSmoothedTV_nonneg {N : ℕ} (α : ℝ) (w : GradFieldSpace N) :
    0 ≤ discreteSmoothedTV α w :=
  Finset.sum_nonneg fun _ _ ↦ smoothedNorm_nonneg α _

/-- Global `ConvexOn` property of `discreteSmoothedTV α` for `0 ≤ α`. -/
theorem convexOn_discreteSmoothedTV {N : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Set.univ : Set (GradFieldSpace N)) (discreteSmoothedTV α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [discreteSmoothedTV_def]
  calc ∑ q : Grid2D N, smoothedNorm α ((a • x + b • y).ofLp q)
      ≤ ∑ q : Grid2D N, (a * smoothedNorm α (x.ofLp q) + b * smoothedNorm α (y.ofLp q)) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        simpa [PiLp.add_apply, PiLp.smul_apply] using
          (convexOn_smoothedNorm hα).2 trivial trivial ha hb hab
    _ = a * (∑ q : Grid2D N, smoothedNorm α (x.ofLp q)) +
          b * (∑ q : Grid2D N, smoothedNorm α (y.ofLp q)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Continuity of `discreteSmoothedTV α`. -/
theorem continuous_discreteSmoothedTV {N : ℕ} (α : ℝ) :
    Continuous (discreteSmoothedTV α : GradFieldSpace N → ℝ) := by
  rw [funext (discreteSmoothedTV_def α)]
  exact continuous_sum_univ fun q ↦ (continuous_smoothedNorm α).comp (PiLp.continuous_apply 2 _ q)

/-- Properness of the extended-real coercion of `discreteSmoothedTV α`. -/
theorem isProperPotential_discreteSmoothedTV_ereal {N : ℕ} (α : ℝ) :
    IsProperPotential (fun w : GradFieldSpace N ↦ (discreteSmoothedTV α w : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Epigraphical convexity of the extended-real coercion of `discreteSmoothedTV α` (`0 ≤ α`). -/
theorem convex_epigraph_discreteSmoothedTV_ereal {N : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {q : GradFieldSpace N × ℝ | (discreteSmoothedTV α q.1 : EReal) ≤ q.2} := by
  convert (convexOn_discreteSmoothedTV (N := N) hα).convex_epigraph using 1
  ext ⟨w, r⟩
  simp [EReal.coe_le_coe_iff]

/-- Lower semicontinuity of the extended-real coercion of `discreteSmoothedTV α`. -/
theorem lowerSemicontinuous_discreteSmoothedTV_ereal {N : ℕ} (α : ℝ) :
    LowerSemicontinuous (fun w : GradFieldSpace N ↦ (discreteSmoothedTV α w : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_discreteSmoothedTV α)).lowerSemicontinuous

/-- Separable extended-real Fenchel conjugate of `discreteSmoothedTV α` on `GradFieldSpace N`:
$$G_\alpha^*(\mathbf{p}) =
  \begin{cases}
    -\sum_{q \in \mathrm{Grid2D}\,N} \sqrt{\alpha(1 - \|\mathbf{p}_q\|_2^2)}, &
      \text{if } \mathbf{p} \in \mathcal{K}, \\
    +\infty, & \text{if } \mathbf{p} \notin \mathcal{K}.
  \end{cases}$$ -/
noncomputable def discreteSmoothedTVDual {N : ℕ} (α : ℝ) (p : GradFieldSpace N) : EReal := by
  classical
  exact if p ∈ dualUnitBall N then
    ((-∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) : ℝ) : EReal)
  else ⊤

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteSmoothedTVDual`. -/
theorem discreteSmoothedTVDual_def {N : ℕ} (α : ℝ) (p : GradFieldSpace N) :
    discreteSmoothedTVDual α p =
      (by classical exact if p ∈ dualUnitBall N then
        ((-∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) : ℝ) : EReal) else ⊤) := by rfl

@[simp, grind =]
theorem discreteSmoothedTVDual_of_mem {N : ℕ} {α : ℝ} {p : GradFieldSpace N}
    (hp : p ∈ dualUnitBall N) :
    discreteSmoothedTVDual α p =
      ((-∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) : ℝ) : EReal) := by
  classical simp [discreteSmoothedTVDual_def, hp]

@[simp, grind =]
theorem discreteSmoothedTVDual_of_notMem {N : ℕ} {α : ℝ} {p : GradFieldSpace N}
    (hp : p ∉ dualUnitBall N) :
    discreteSmoothedTVDual α p = ⊤ := by
  classical simp [discreteSmoothedTVDual_def, hp]

/-- Pixelwise sum decomposition of `discreteSmoothedTVDual α p`. -/
theorem discreteSmoothedTVDual_eq_sum {N : ℕ} (α : ℝ) (p : GradFieldSpace N) :
    discreteSmoothedTVDual α p = ∑ q : Grid2D N, smoothedNormDual α (p.ofLp q) := by
  by_cases hp : p ∈ dualUnitBall N
  · rw [discreteSmoothedTVDual_of_mem hp, ← Finset.sum_neg_distrib, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [smoothedNormDual_of_norm_le (mem_dualUnitBall_iff.mp hp q), EReal.coe_neg]
  · rw [discreteSmoothedTVDual_of_notMem hp]
    rw [mem_dualUnitBall_iff, not_forall] at hp
    obtain ⟨q₀, hq₀⟩ := hp
    exact (ereal_sum_eq_top_of_mem Finset.univ (fun q _ ↦ smoothedNormDual_ne_bot α (p.ofLp q))
      (Finset.mem_univ q₀) (smoothedNormDual_of_one_lt_norm (lt_of_not_ge hq₀))).symm

/-- **Exact separable Legendre–Fenchel conjugate of `discreteSmoothedTV`**: for `0 ≤ α`,
$$(G_\alpha)^*(\mathbf{p}) = G_\alpha^*(\mathbf{p})$$
on `GradFieldSpace N`. -/
theorem fenchelConjugate_discreteSmoothedTV {N : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (p : GradFieldSpace N) :
    TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
      (fun w ↦ (discreteSmoothedTV α w : EReal)) p = discreteSmoothedTVDual α p := by
  by_cases hp : p ∈ dualUnitBall N
  · rw [discreteSmoothedTVDual_of_mem hp]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun w ↦ ?_) ?_
    · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        show ⟪w, p⟫_ℝ = ∑ q : Grid2D N, ⟪w.ofLp q, p.ofLp q⟫_ℝ by rw [PiLp.inner_apply],
        discreteSmoothedTV_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun t ↦ (smoothedNorm α t : EReal)) (w.ofLp q) (p.ofLp q)
      rw [fenchelConjugate_smoothedNorm_eq hα,
        smoothedNormDual_of_norm_le (mem_dualUnitBall_iff.mp hp q),
        innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle
      exact hle
    · by_contra! hlt
      set F := TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
        (fun w ↦ (discreteSmoothedTV α w : EReal)) p
      have hne_bot : F ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ (GradFieldSpace N))
          (f := fun w ↦ (discreteSmoothedTV α w : EReal)) (x := 0) (EReal.coe_ne_top _) p
      have hne_top : F ≠ ⊤ := hlt.ne_top
      set r : ℝ := F.toReal
      have hr_eq : (r : EReal) = F := EReal.coe_toReal hne_top hne_bot
      set target : ℝ := -∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2))
      have hr_lt : r < target := by
        rw [← hr_eq] at hlt
        exact EReal.coe_lt_coe_iff.mp hlt
      let M : ℝ := (Fintype.card (Grid2D N) : ℝ) + 1
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      let ε : ℝ := (target - r) / M
      have hε : 0 < ε := div_pos (sub_pos.mpr hr_lt) hM_pos
      have hex (q : Grid2D N) : ∃ t : EuclideanSpace ℝ (Fin 2),
          -Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) - ε < ⟪t, p.ofLp q⟫_ℝ - smoothedNorm α t := by
        have hconj := fenchelConjugate_smoothedNorm_eq hα (p.ofLp q)
        rw [smoothedNormDual_of_norm_le (mem_dualUnitBall_iff.mp hp q)] at hconj
        by_contra! hall
        have hbd : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun t ↦ (smoothedNorm α t : EReal)) (p.ofLp q) ≤
            ((-Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) - ε : ℝ) : EReal) :=
          TauCeti.fenchelConjugate_le _ fun t ↦ by
            rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            exact hall t
        rw [hconj, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hbd
        linarith
      classical
      choose t ht using hex
      let w₀ : GradFieldSpace N := WithLp.toLp 2 t
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace N))
        (fun w ↦ (discreteSmoothedTV α w : EReal)) w₀ p
      change ((⟪w₀, p⟫_ℝ : EReal) - (discreteSmoothedTV α w₀ : EReal)) ≤ F at hsub
      rw [← hr_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        show ⟪w₀, p⟫_ℝ = ∑ q : Grid2D N, ⟪t q, p.ofLp q⟫_ℝ by rw [PiLp.inner_apply],
        discreteSmoothedTV_def, ← Finset.sum_sub_distrib] at hsub
      have hsum_gt : ∑ q : Grid2D N, (-Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) - ε) ≤
          ∑ q : Grid2D N, (⟪t q, p.ofLp q⟫_ℝ - smoothedNorm α (t q)) :=
        Finset.sum_le_sum fun q _ ↦ (ht q).le
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum_gt
      have hcard_eps : (Fintype.card (Grid2D N) : ℝ) * ε < target - r := by
        dsimp only [ε]
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ hM_pos).mpr (by dsimp only [M]; nlinarith [sub_pos.mpr hr_lt])
      dsimp only [target] at hcard_eps
      linarith
  · rw [discreteSmoothedTVDual_of_notMem hp]
    rw [mem_dualUnitBall_iff, not_forall] at hp
    obtain ⟨q₀, hq₀⟩ := hp
    have hgt : 1 < ‖p.ofLp q₀‖ := lt_of_not_ge hq₀
    by_contra hne_top
    set F := TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
      (fun w ↦ (discreteSmoothedTV α w : EReal)) p
    have hne_bot : F ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ (GradFieldSpace N))
        (f := fun w ↦ (discreteSmoothedTV α w : EReal)) (x := 0) (EReal.coe_ne_top _) p
    set r : ℝ := F.toReal
    have hr_eq : (r : EReal) = F := EReal.coe_toReal hne_top hne_bot
    have hconj_top := fenchelConjugate_smoothedNorm_eq hα (p.ofLp q₀)
    rw [smoothedNormDual_of_one_lt_norm hgt] at hconj_top
    let C : ℝ := ∑ q ∈ Finset.univ.erase q₀, Real.sqrt α
    have hnot_le : ¬ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun t ↦ (smoothedNorm α t : EReal)) (p.ofLp q₀) ≤ ((r + C + 1 : ℝ) : EReal) := by
      rw [hconj_top, top_le_iff]
      exact EReal.coe_ne_top _
    have hex : ∃ t₀ : EuclideanSpace ℝ (Fin 2),
        r + C + 1 < ⟪t₀, p.ofLp q₀⟫_ℝ - smoothedNorm α t₀ := by
      by_contra! hall
      exact hnot_le (TauCeti.fenchelConjugate_le _ fun t ↦ by
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact hall t)
    obtain ⟨t₀, ht₀⟩ := hex
    classical
    let w₀ : GradFieldSpace N := WithLp.toLp 2 (fun q ↦ if q = q₀ then t₀ else 0)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (GradFieldSpace N))
      (fun w ↦ (discreteSmoothedTV α w : EReal)) w₀ p
    change ((⟪w₀, p⟫_ℝ : EReal) - (discreteSmoothedTV α w₀ : EReal)) ≤ F at hsub
    rw [← hr_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    have hinner : ⟪w₀, p⟫_ℝ = ⟪t₀, p.ofLp q₀⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine (Fintype.sum_eq_single q₀ fun q hq ↦ ?_).trans ?_
      · simp [w₀, hq]
      · simp [w₀]
    have htv : discreteSmoothedTV α w₀ = smoothedNorm α t₀ + C := by
      rw [discreteSmoothedTV_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
      congr 1
      · simp [w₀]
      · exact Finset.sum_congr rfl fun q hq ↦ by
          simp [w₀, Finset.ne_of_mem_erase hq]
    linarith

/-- Regularity (properness, epigraphical convexity, lower semicontinuity) of
`discreteSmoothedTVDual α` for `0 ≤ α`. -/
theorem regularity_discreteSmoothedTVDual {N : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    IsProperPotential (discreteSmoothedTVDual α : GradFieldSpace N → EReal) ∧
      Convex ℝ {q : GradFieldSpace N × ℝ | discreteSmoothedTVDual α q.1 ≤ q.2} ∧
      LowerSemicontinuous (discreteSmoothedTVDual α : GradFieldSpace N → EReal) := by
  have hfun : (discreteSmoothedTVDual α : GradFieldSpace N → EReal) =
      TauCeti.fenchelConjugate (innerₗ (GradFieldSpace N))
        (fun w ↦ (discreteSmoothedTV α w : EReal)) :=
    funext fun p ↦ (fenchelConjugate_discreteSmoothedTV hα p).symm
  rw [hfun]
  exact fenchelConjugate_innerₗ_regularity
    (isProperPotential_discreteSmoothedTV_ereal α)
    (convex_epigraph_discreteSmoothedTV_ereal hα)
    (lowerSemicontinuous_discreteSmoothedTV_ereal α)

/-! ### 2. Discrete Variational Model `(6)` and Saddle-Point Formulation `(7)` -/

/-- Discrete data-fidelity functional $F(u) = \frac{\lambda}{2}\|K_k u - f\|_X^2$ on
`ImageSpace N`. -/
noncomputable def discreteDataFidelity {N : ℕ} (lam : ℝ) (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    ℝ :=
  (lam / 2) * ‖bccbBlurCLM k u - f‖ ^ 2

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteDataFidelity`. -/
theorem discreteDataFidelity_def {N : ℕ} (lam : ℝ) (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    discreteDataFidelity lam k f u = (lam / 2) * ‖bccbBlurCLM k u - f‖ ^ 2 := by rfl

/-- Convexity of `discreteDataFidelity lam k f` for `0 ≤ lam`. -/
theorem convexOn_discreteDataFidelity {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (k : Grid2D N → ℝ)
    (f : ImageSpace N) :
    ConvexOn ℝ Set.univ (discreteDataFidelity lam k f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [discreteDataFidelity_def, smul_eq_mul]
  let K := bccbBlurCLM k
  have hvec : K (a • x + b • y) - f = a • (K x - f) + b • (K y - f) := by
    calc K (a • x + b • y) - f
        = a • K x + b • K y - (a + b) • f := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (K x - f) + b • (K y - f) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖K (a • x + b • y) - f‖ ≤ a * ‖K x - f‖ + b * ‖K y - f‖ := by
    rw [hvec]
    exact (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖K (a • x + b • y) - f‖ ^ 2 ≤ a * ‖K x - f‖ ^ 2 + b * ‖K y - f‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖K x - f‖ ^ 2 + b * ‖K y - f‖ ^ 2 -
        (a * ‖K x - f‖ + b * ‖K y - f‖) ^ 2 =
        a * b * (‖K x - f‖ - ‖K y - f‖) ^ 2 := by
      linear_combination (a * ‖K x - f‖ ^ 2 + b * ‖K y - f‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖K x - f‖ - ‖K y - f‖), mul_nonneg ha hb]
  calc (lam / 2) * ‖K (a • x + b • y) - f‖ ^ 2
      ≤ (lam / 2) * (a * ‖K x - f‖ ^ 2 + b * ‖K y - f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = a * ((lam / 2) * ‖K x - f‖ ^ 2) + b * ((lam / 2) * ‖K y - f‖ ^ 2) := by ring

/-- Continuity of `discreteDataFidelity lam k f`. -/
theorem continuous_discreteDataFidelity {N : ℕ} (lam : ℝ) (k : Grid2D N → ℝ)
    (f : ImageSpace N) :
    Continuous (discreteDataFidelity lam k f) := by
  rw [funext (discreteDataFidelity_def lam k f)]
  exact continuous_const.mul (((bccbBlurCLM k).continuous.sub continuous_const).norm.pow 2)

/-- Extended-real version of `discreteDataFidelity`. -/
noncomputable def discreteDataFidelityEReal {N : ℕ} (lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) : EReal :=
  (discreteDataFidelity lam k f u : EReal)

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteDataFidelityEReal`. -/
theorem discreteDataFidelityEReal_def {N : ℕ} (lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) :
    discreteDataFidelityEReal lam k f u = (discreteDataFidelity lam k f u : EReal) := by rfl

/-- Regularity of `discreteDataFidelityEReal` (`0 ≤ lam`). -/
theorem regularity_discreteDataFidelityEReal {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Grid2D N → ℝ) (f : ImageSpace N) :
    IsProperPotential (discreteDataFidelityEReal lam k f) ∧
      Convex ℝ {q : ImageSpace N × ℝ | discreteDataFidelityEReal lam k f q.1 ≤ q.2} ∧
      LowerSemicontinuous (discreteDataFidelityEReal lam k f) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_,
    (continuous_coe_real_ereal.comp (continuous_discreteDataFidelity lam k f)).lowerSemicontinuous⟩
  convert (convexOn_discreteDataFidelity hlam k f).convex_epigraph using 1
  ext ⟨u, r⟩
  simp [discreteDataFidelityEReal, EReal.coe_le_coe_iff]

/-- Exact subdifferential of `discreteDataFidelityEReal`:
$\partial F(u) = \{\lambda K_k^* (K_k u - f)\}$ for `0 ≤ lam`. -/
theorem subdifferential_discreteDataFidelityEReal {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (k : Grid2D N → ℝ) (f u g : ImageSpace N) :
    g ∈ TauCeti.subdifferential (innerₗ (ImageSpace N)) (discreteDataFidelityEReal lam k f) u ↔
      g = lam • (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f) := by
  let K := bccbBlurCLM k
  let g₀ : ImageSpace N := lam • K.adjoint (K u - f)
  have hfun : discreteDataFidelityEReal lam k f =
      fun v ↦ (discreteDataFidelity lam k f v : EReal) := by rfl
  have hmem : g₀ ∈ TauCeti.subdifferential (innerₗ (ImageSpace N))
      (discreteDataFidelityEReal lam k f) u := by
    rw [hfun, TauCeti.mem_subdifferential_coe_iff]
    intro v
    rw [innerₗ_apply_apply, discreteDataFidelity_def, discreteDataFidelity_def]
    have hsplit : bccbBlurCLM k v - f = (bccbBlurCLM k u - f) + bccbBlurCLM k (v - u) := by
      rw [map_sub]; abel
    have hnorm : ‖bccbBlurCLM k v - f‖ ^ 2 =
        ‖bccbBlurCLM k u - f‖ ^ 2 +
          2 * ⟪v - u, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ +
          ‖bccbBlurCLM k (v - u)‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real (bccbBlurCLM k u - f) (bccbBlurCLM k (v - u)),
        real_inner_comm (bccbBlurCLM k (v - u)) (bccbBlurCLM k u - f),
        ContinuousLinearMap.adjoint_inner_right]
    have hinner : ⟪v - u, g₀⟫_ℝ =
        lam * ⟪v - u, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ :=
      real_inner_smul_right (v - u) _ lam
    have hnn : 0 ≤ (lam / 2) * ‖bccbBlurCLM k (v - u)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ hmem⟩
  rw [hfun, TauCeti.mem_subdifferential_coe_iff] at hg
  let d := g - g₀
  by_cases hd : d = 0
  · exact sub_eq_zero.mp hd
  · exfalso
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    let M : ℝ := (lam / 2) * ‖bccbBlurCLM k d‖ ^ 2 + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let t : ℝ := ‖d‖ ^ 2 / (2 * M)
    have ht_pos : 0 < t := div_pos hd_pos (by positivity)
    have h1 := hg (u + t • d)
    rw [innerₗ_apply_apply, add_sub_cancel_left, discreteDataFidelity_def,
      discreteDataFidelity_def] at h1
    have hsplit : bccbBlurCLM k (u + t • d) - f =
        (bccbBlurCLM k u - f) + t • bccbBlurCLM k d := by
      rw [map_add, map_smul]; abel
    have hnorm : ‖bccbBlurCLM k (u + t • d) - f‖ ^ 2 =
        ‖bccbBlurCLM k u - f‖ ^ 2 +
          2 * t * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ +
          t ^ 2 * ‖bccbBlurCLM k d‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real (bccbBlurCLM k u - f) (t • bccbBlurCLM k d),
        real_inner_smul_right, real_inner_comm (bccbBlurCLM k d) (bccbBlurCLM k u - f),
        ContinuousLinearMap.adjoint_inner_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow]
      ring
    have hinner_diff :
        ⟪t • d, g⟫_ℝ -
          (lam / 2) * (2 * t * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ) =
          t * ‖d‖ ^ 2 := by
      have hsub_inner :
          ⟪d, g⟫_ℝ - lam * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ = ‖d‖ ^ 2 := by
        calc ⟪d, g⟫_ℝ - lam * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ
            = ⟪d, g - g₀⟫_ℝ := by rw [inner_sub_right, real_inner_smul_right]
          _ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
      rw [real_inner_smul_left]
      calc t * ⟪d, g⟫_ℝ -
            (lam / 2) * (2 * t * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ)
          = t * (⟪d, g⟫_ℝ - lam * ⟪d, (bccbBlurCLM k).adjoint (bccbBlurCLM k u - f)⟫_ℝ) := by ring
        _ = t * ‖d‖ ^ 2 := by rw [hsub_inner]
    have hquad_le : t * ‖d‖ ^ 2 ≤ (lam / 2) * (t ^ 2 * ‖bccbBlurCLM k d‖ ^ 2) := by
      rw [hnorm] at h1
      linarith
    have hdiv : ‖d‖ ^ 2 ≤ t * ((lam / 2) * ‖bccbBlurCLM k d‖ ^ 2) := by nlinarith
    have hstrict : t * ((lam / 2) * ‖bccbBlurCLM k d‖ ^ 2) < ‖d‖ ^ 2 := by
      calc t * ((lam / 2) * ‖bccbBlurCLM k d‖ ^ 2)
          < t * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) ht_pos
        _ = ‖d‖ ^ 2 / 2 := by dsimp only [t]; field_simp [hM_pos.ne']
        _ < ‖d‖ ^ 2 := by linarith
    linarith

/-- Discrete minimized-surface restoration energy combining quadratic data fidelity and the pixel
sum of smoothed gradient norms:
$$\mathcal{E}_{\alpha, \lambda}^{\mathrm{disc}}(u) =
  \frac{\lambda}{2}\|K_k u - f\|_X^2 +
  \sum_{q \in \mathrm{Grid2D}\,N} \sqrt{\alpha + |(\nabla u)_q|_2^2}.$$ -/
noncomputable def discreteRestorationEnergy {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) : ℝ :=
  discreteDataFidelity lam k f u + discreteSmoothedTV α (discreteGrad N u)

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteRestorationEnergy`. -/
theorem discreteRestorationEnergy_def {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) :
    discreteRestorationEnergy α lam k f u =
      discreteDataFidelity lam k f u + discreteSmoothedTV α (discreteGrad N u) := by rfl

/-- Primal–dual saddle Lagrangian associated with `discreteRestorationEnergy`:
$$\mathcal{L}_{\alpha, \lambda}(u, \mathbf{p}) =
  \frac{\lambda}{2}\|K_k u - f\|_X^2 - \langle u, \mathrm{div}\,\mathbf{p}\rangle_X +
  \sum_{q \in \mathrm{Grid2D}\,N} \sqrt{\alpha(1 - \|\mathbf{p}_q\|_2^2)}.$$ -/
noncomputable def discreteSaddleLagrangian {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) (p : GradFieldSpace N) : ℝ :=
  discreteDataFidelity lam k f u - ⟪u, discreteDiv N p⟫_ℝ +
    ∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2))

/-- Definitional formula for `Papers.arxiv_1605_09113.discreteSaddleLagrangian`. -/
theorem discreteSaddleLagrangian_def {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) (p : GradFieldSpace N) :
    discreteSaddleLagrangian α lam k f u p =
      discreteDataFidelity lam k f u - ⟪u, discreteDiv N p⟫_ℝ +
        ∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) := by rfl

/-- Rewrite of `discreteSaddleLagrangian` via summation by parts
$-\langle u, \mathrm{div}\,\mathbf{p}\rangle_X = \langle \nabla u, \mathbf{p}\rangle_Y$. -/
theorem discreteSaddleLagrangian_eq_inner_grad {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ)
    (f u : ImageSpace N) (p : GradFieldSpace N) :
    discreteSaddleLagrangian α lam k f u p =
      discreteDataFidelity lam k f u + ⟪discreteGrad N u, p⟫_ℝ +
        ∑ q : Grid2D N, Real.sqrt (α * (1 - ‖p.ofLp q‖ ^ 2)) := by
  rw [discreteSaddleLagrangian_def, inner_discreteDiv_eq_neg_inner_discreteGrad, sub_neg_eq_add]

/-- Saddle-point predicate on $X \times \mathcal{K}$ for `discreteSaddleLagrangian`:
$\mathbf{p}^* \in \mathcal{K}$ and
$$\forall \mathbf{p} \in \mathcal{K},\;
  \mathcal{L}(u^*, \mathbf{p}) \le \mathcal{L}(u^*, \mathbf{p}^*)
  \quad\text{and}\quad
  \forall u \in X,\; \mathcal{L}(u^*, \mathbf{p}^*) \le \mathcal{L}(u, \mathbf{p}^*).$$ -/
def IsDiscreteSaddlePoint {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ) (f uStar : ImageSpace N)
    (pStar : GradFieldSpace N) : Prop :=
  pStar ∈ dualUnitBall N ∧
    (∀ p ∈ dualUnitBall N,
      discreteSaddleLagrangian α lam k f uStar p ≤
        discreteSaddleLagrangian α lam k f uStar pStar) ∧
    (∀ u : ImageSpace N,
      discreteSaddleLagrangian α lam k f uStar pStar ≤
        discreteSaddleLagrangian α lam k f u pStar)

/-- Definitional formula for `Papers.arxiv_1605_09113.IsDiscreteSaddlePoint`. -/
theorem isDiscreteSaddlePoint_def {N : ℕ} (α lam : ℝ) (k : Grid2D N → ℝ) (f uStar : ImageSpace N)
    (pStar : GradFieldSpace N) :
    IsDiscreteSaddlePoint α lam k f uStar pStar =
      (pStar ∈ dualUnitBall N ∧
        (∀ p ∈ dualUnitBall N,
          discreteSaddleLagrangian α lam k f uStar p ≤
            discreteSaddleLagrangian α lam k f uStar pStar) ∧
        (∀ u : ImageSpace N,
          discreteSaddleLagrangian α lam k f uStar pStar ≤
            discreteSaddleLagrangian α lam k f u pStar)) := by rfl

@[grind =]
theorem isDiscreteSaddlePoint_iff {N : ℕ} {α lam : ℝ} {k : Grid2D N → ℝ}
    {f uStar : ImageSpace N} {pStar : GradFieldSpace N} :
    IsDiscreteSaddlePoint α lam k f uStar pStar ↔
      pStar ∈ dualUnitBall N ∧
        (∀ p ∈ dualUnitBall N,
          discreteSaddleLagrangian α lam k f uStar p ≤
            discreteSaddleLagrangian α lam k f uStar pStar) ∧
        (∀ u : ImageSpace N,
          discreteSaddleLagrangian α lam k f uStar pStar ≤
            discreteSaddleLagrangian α lam k f u pStar) := by rfl

/-- Compactness of the dual feasible ball $\mathcal{K} = \mathrm{dualUnitBall}\;N$. -/
theorem isCompact_dualUnitBall (N : ℕ) : IsCompact (dualUnitBall N) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : dualUnitBall N = ⋂ q : Grid2D N,
        {p : GradFieldSpace N | ‖p.ofLp q‖ ≤ 1} := by
      ext p; simp [dualUnitBall_def]
    rw [heq]
    exact isClosed_iInter fun q ↦
      isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ q)) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (Fintype.card (Grid2D N)), ?_⟩
    intro p hp
    have hsq : ‖p‖ ^ 2 ≤ Fintype.card (Grid2D N) := by
      rw [norm_sq_gradFieldSpace_eq_sum]
      calc ∑ q : Grid2D N, ‖p.ofLp q‖ ^ 2
          ≤ ∑ _q : Grid2D N, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
            nlinarith [mem_dualUnitBall_iff.mp hp q, norm_nonneg (p.ofLp q)]
        _ = Fintype.card (Grid2D N) := by simp
    exact Real.le_sqrt_of_sq_le (by simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using hsq)

/-- **Dual maximization identity**: for `0 ≤ α`, the discrete restoration energy equals the
attained maximum of `discreteSaddleLagrangian` over $\mathcal{K}$:
$$\mathcal{E}_{\alpha, \lambda}^{\mathrm{disc}}(u) =
  \sup_{\mathbf{p} \in \mathcal{K}} \mathcal{L}_{\alpha, \lambda}(u, \mathbf{p}),$$
and there exists $\mathbf{p}_u \in \mathcal{K}$ achieving this supremum. -/
theorem discreteRestorationEnergy_eq_sSup_saddle {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (lam : ℝ)
    (k : Grid2D N → ℝ) (f u : ImageSpace N) :
    (∃ pMax ∈ dualUnitBall N,
      discreteSaddleLagrangian α lam k f u pMax = discreteRestorationEnergy α lam k f u ∧
      ∀ p ∈ dualUnitBall N,
        discreteSaddleLagrangian α lam k f u p ≤ discreteSaddleLagrangian α lam k f u pMax) ∧
    discreteRestorationEnergy α lam k f u =
      sSup ((discreteSaddleLagrangian α lam k f u) '' dualUnitBall N) := by
  have hex_pixel (q : Grid2D N) : ∃ s : EuclideanSpace ℝ (Fin 2), ‖s‖ ≤ 1 ∧
      ⟪(discreteGrad N u).ofLp q, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2)) =
        smoothedNorm α ((discreteGrad N u).ofLp q) ∧
      ∀ s' : EuclideanSpace ℝ (Fin 2), ‖s'‖ ≤ 1 →
        ⟪(discreteGrad N u).ofLp q, s'⟫_ℝ + Real.sqrt (α * (1 - ‖s'‖ ^ 2)) ≤
          smoothedNorm α ((discreteGrad N u).ofLp q) := by
    let t := (discreteGrad N u).ofLp q
    have hsup := smoothedNorm_eq_sSup_closedBall hα t
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_closedBall 0 1
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s ↦ ⟪t, s⟫_ℝ + Real.sqrt (α * (1 - ‖s‖ ^ 2))
    have hcont : Continuous φ :=
      (continuous_const.inner continuous_id).add
        ((continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).sqrt)
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    have hs₀_eq : φ s₀ = smoothedNorm α t := by
      rw [hsup]
      exact le_antisymm
        (le_csSup (hcomp.bddAbove_image hcont.continuousOn) ⟨s₀, hs₀_mem, rfl⟩)
        (csSup_le (hne.image φ) (by rintro _ ⟨s', hs', rfl⟩; exact hs₀_max hs'))
    exact ⟨s₀, mem_closedBall_zero_iff.mp hs₀_mem, hs₀_eq,
      fun s' hs' ↦ (hs₀_max (mem_closedBall_zero_iff.mpr hs')).trans_eq hs₀_eq⟩
  classical
  choose s hs_norm hs_eq hs_le using hex_pixel
  let pMax : GradFieldSpace N := WithLp.toLp 2 s
  have hpMax_mem : pMax ∈ dualUnitBall N := mem_dualUnitBall_iff.mpr fun q ↦ hs_norm q
  have hpMax_val : discreteSaddleLagrangian α lam k f u pMax =
      discreteRestorationEnergy α lam k f u := by
    rw [discreteSaddleLagrangian_eq_inner_grad, discreteRestorationEnergy_def,
      discreteSmoothedTV_def, show ⟪discreteGrad N u, pMax⟫_ℝ =
        ∑ q : Grid2D N, ⟪(discreteGrad N u).ofLp q, s q⟫_ℝ by rw [PiLp.inner_apply],
      add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (discreteDataFidelity lam k f u + ·)
      (Finset.sum_congr rfl fun q _ ↦ hs_eq q)
  have hpMax_ub : ∀ p ∈ dualUnitBall N,
      discreteSaddleLagrangian α lam k f u p ≤ discreteRestorationEnergy α lam k f u := by
    intro p hp
    rw [discreteSaddleLagrangian_eq_inner_grad, discreteRestorationEnergy_def,
      discreteSmoothedTV_def, show ⟪discreteGrad N u, p⟫_ℝ =
        ∑ q : Grid2D N, ⟪(discreteGrad N u).ofLp q, p.ofLp q⟫_ℝ by rw [PiLp.inner_apply],
      add_assoc, ← Finset.sum_add_distrib]
    exact add_le_add (le_refl _)
      (Finset.sum_le_sum fun q _ ↦ hs_le q (p.ofLp q) (mem_dualUnitBall_iff.mp hp q))
  refine ⟨⟨pMax, hpMax_mem, hpMax_val, fun p hp ↦ (hpMax_ub p hp).trans_eq hpMax_val.symm⟩, ?_⟩
  exact le_antisymm
    (le_csSup ⟨discreteRestorationEnergy α lam k f u,
      by rintro _ ⟨p, hp, rfl⟩; exact hpMax_ub p hp⟩ ⟨pMax, hpMax_mem, hpMax_val⟩)
    (csSup_le ⟨_, pMax, hpMax_mem, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hpMax_ub p hp))

/-! ### 3. Unconditional Existence of Global Minimizers and KKT Saddle Bridge -/

private lemma exists_pos_coercive_on_orthogonal_ker {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) :
    ∃ c > 0, ∀ v ∈ (LinearMap.ker T.toLinearMap)ᗮ, c * ‖v‖ ≤ ‖T v‖ := by
  let U : Submodule ℝ E := (LinearMap.ker T.toLinearMap)ᗮ
  by_cases hU : ∀ v ∈ U, v = 0
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    rw [hU v hv]; simp
  · push Not at hU
    obtain ⟨v₀, hv₀U, hv₀_ne⟩ := hU
    have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let S : Set E := (U : Set E) ∩ Metric.sphere 0 1
    have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : E) 1).inter_left U.isClosed_of_finiteDimensional
    have hS_ne : S.Nonempty := ⟨‖v₀‖⁻¹ • v₀, U.smul_mem _ hv₀U, by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm.le),
        inv_mul_cancel₀ hv₀_norm.ne']⟩
    obtain ⟨w, ⟨hwU, hw_sph⟩, hw_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (continuous_norm.comp T.continuous).continuousOn
    have hw_T_ne : T w ≠ 0 := by
      intro hTw
      have hwK : w ∈ LinearMap.ker T.toLinearMap := hTw
      have hw0 : w = 0 := Submodule.mem_bot ℝ |>.mp
        (Submodule.inf_orthogonal_eq_bot (LinearMap.ker T.toLinearMap) ▸ ⟨hwK, hwU⟩)
      rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw_sph
      exact one_ne_zero hw_sph.symm
    refine ⟨‖T w‖, norm_pos_iff.mpr hw_T_ne, fun v hvU ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_unit : ‖v‖⁻¹ • v ∈ S := ⟨U.smul_mem _ hvU, by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']⟩
      have hle : ‖T w‖ ≤ ‖T (‖v‖⁻¹ • v)‖ := hw_min hv_unit
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_eq_div,
        le_div_iff₀ hv_pos] at hle
      exact hle

private lemma periodicNext_iterate {N : ℕ} (m : ℕ) (i : Fin N) :
    (periodicNext^[m] i).val = (i.val + m) % N := by
  induction m generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases hlt : i.val + 1 < N
    · rw [periodicNext_val_of_lt hlt, show i.val + 1 + m = i.val + (m + 1) by omega]
    · have hi : i.val + 1 = N := by have := i.isLt; omega
      rw [periodicNext_val_of_not_lt hlt, zero_add, show i.val + (m + 1) = m + 1 * N by omega,
        Nat.add_mul_mod_self_right]

/-- Constant-kernel characterization for `discreteGrad N`: $\nabla u = 0$ iff $u$ is constant
across all pixels on `Grid2D N`. -/
theorem discreteGrad_eq_zero_iff_const {N : ℕ} (u : ImageSpace N) :
    discreteGrad N u = 0 ↔ ∀ q₁ q₂ : Grid2D N, u.ofLp q₁ = u.ofLp q₂ := by
  refine ⟨fun hgrad q₁ q₂ ↦ ?_, fun hconst ↦ ?_⟩
  · have : NeZero N := ⟨q₁.1.pos.ne'⟩
    have hx (i j : Fin N) : u.ofLp (periodicNext i, j) = u.ofLp (i, j) := by
      have h0 : ((discreteGrad N u).ofLp (i, j)).ofLp 0 = 0 := by rw [hgrad]; rfl
      rw [discreteGrad_coord0, fwdDiffX_apply, sub_eq_zero] at h0
      exact h0
    have hy (i j : Fin N) : u.ofLp (i, periodicNext j) = u.ofLp (i, j) := by
      have h1 : ((discreteGrad N u).ofLp (i, j)).ofLp 1 = 0 := by rw [hgrad]; rfl
      rw [discreteGrad_coord1, fwdDiffY_apply, sub_eq_zero] at h1
      exact h1
    have hx_iter (m : ℕ) (j : Fin N) : u.ofLp (periodicNext^[m] 0, j) = u.ofLp (0, j) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hx, ih]
    have hy_iter (i : Fin N) (m : ℕ) : u.ofLp (i, periodicNext^[m] 0) = u.ofLp (i, 0) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hy, ih]
    have hq_eq (q : Grid2D N) : u.ofLp q = u.ofLp (0, 0) := by
      have h1 : periodicNext^[q.1.val] (0 : Fin N) = q.1 := by
        ext; rw [periodicNext_iterate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt q.1.isLt]
      have h2 : periodicNext^[q.2.val] (0 : Fin N) = q.2 := by
        ext; rw [periodicNext_iterate, Fin.val_zero, zero_add, Nat.mod_eq_of_lt q.2.isLt]
      calc u.ofLp q = u.ofLp (periodicNext^[q.1.val] 0, periodicNext^[q.2.val] 0) := by rw [h1, h2]
        _ = u.ofLp (periodicNext^[q.1.val] 0, 0) := hy_iter _ _
        _ = u.ofLp (0, 0) := hx_iter _ 0
    rw [hq_eq q₁, hq_eq q₂]
  · ext q r
    fin_cases r
    · change ((discreteGrad N u).ofLp q).ofLp 0 = 0
      rw [discreteGrad_coord0, fwdDiffX_apply, hconst _ _, sub_self]
    · change ((discreteGrad N u).ofLp q).ofLp 1 = 0
      rw [discreteGrad_coord1, fwdDiffY_apply, hconst _ _, sub_self]

private lemma bccbBlurCLM_apply_of_mem_ker_grad {N : ℕ} (k : Grid2D N → ℝ) {z : ImageSpace N}
    (hz : z ∈ LinearMap.ker (discreteGrad N).toLinearMap) :
    bccbBlurCLM k z = (∑ r : Grid2D N, k r) • z := by
  have hconst := (discreteGrad_eq_zero_iff_const z).mp hz
  ext q
  have : NeZero N := ⟨q.1.pos.ne'⟩
  simp only [bccbBlurCLM_apply, Matrix.mulVec, dotProduct, Matrix.bccb2D_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hterm : ∀ p : Grid2D N, k (q.1 - p.1, q.2 - p.2) * z.ofLp p =
      k (q.1 - p.1, q.2 - p.2) * z.ofLp q := fun p ↦ by rw [hconst p q]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  let e : Equiv.Perm (Grid2D N) :=
    { toFun := fun p ↦ (q.1 - p.1, q.2 - p.2)
      invFun := fun r ↦ (q.1 - r.1, q.2 - r.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (sub_sub_cancel q.1 p₁) (sub_sub_cancel q.2 p₂)
      right_inv := fun ⟨r₁, r₂⟩ ↦ Prod.ext (sub_sub_cancel q.1 r₁) (sub_sub_cancel q.2 r₂) }
  exact Equiv.sum_comp e k

/-- **Unconditional existence of a global minimizer**: for any $N$, `0 ≤ α`, `0 < lam`, any
periodic kernel $k : \mathrm{Grid2D}\,N \to \mathbb{R}$ (even when $\sum_q k_q = 0$ or $K_k = 0$),
and any $f \in X$, `discreteRestorationEnergy α lam k f` attains its global minimum on
`ImageSpace N`. -/
theorem exists_discrete_minimizer {N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (k : Grid2D N → ℝ) (f : ImageSpace N) :
    ∃ uStar : ImageSpace N,
      IsMinOn (discreteRestorationEnergy α lam k f) Set.univ uStar := by
  let U : Submodule ℝ (ImageSpace N) := LinearMap.ker (discreteGrad N).toLinearMap
  let V : Submodule ℝ (ImageSpace N) := Uᗮ
  let P_V : ImageSpace N →L[ℝ] ImageSpace N := V.starProjection
  let P_U : ImageSpace N →L[ℝ] ImageSpace N := U.starProjection
  have hdecomp (u : ImageSpace N) : P_U u + P_V u = u := by
    have hv : u - P_U u ∈ V := Submodule.sub_starProjection_mem_orthogonal u
    have hPV_sub : P_V (u - P_U u) = u - P_U u := Submodule.starProjection_eq_self_iff.mpr hv
    have hPV_PU : P_V (P_U u) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).mpr
        (Submodule.le_orthogonal_orthogonal U (Submodule.starProjection_apply_mem U u))
    rw [map_sub, hPV_PU, sub_zero] at hPV_sub
    rw [hPV_sub]; abel
  obtain ⟨c_g, hc_g_pos, hc_g⟩ := exists_pos_coercive_on_orthogonal_ker (discreteGrad N)
  have hnorm_tv (w : GradFieldSpace N) : ‖w‖ ≤ discreteSmoothedTV α w := by
    have h0 : ‖w‖ ≤ discreteSmoothedTV 0 w := by
      have hsq : ‖w‖ ^ 2 ≤ (discreteSmoothedTV 0 w) ^ 2 := by
        rw [norm_sq_gradFieldSpace_eq_sum, discreteSmoothedTV_zero_alpha]
        classical
        have hsum_sq : ∀ s : Finset (Grid2D N),
            ∑ q ∈ s, ‖w.ofLp q‖ ^ 2 ≤ (∑ q ∈ s, ‖w.ofLp q‖) ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have hnn : 0 ≤ ∑ q ∈ s, ‖w.ofLp q‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            nlinarith [norm_nonneg (w.ofLp a)]
        exact hsum_sq Finset.univ
      have htv0_nn : 0 ≤ discreteSmoothedTV 0 w := discreteSmoothedTV_nonneg 0 w
      exact le_of_sq_le_sq hsq htv0_nn
    refine h0.trans ?_
    rw [discreteSmoothedTV_def, discreteSmoothedTV_def]
    exact Finset.sum_le_sum fun q _ ↦ Real.sqrt_le_sqrt (by linarith)
  have hV_bound (u : ImageSpace N) :
      c_g * ‖P_V u‖ ≤ discreteRestorationEnergy α lam k f u := by
    have hgrad_eq : discreteGrad N (P_V u) = discreteGrad N u := by
      have hPU_ker : discreteGrad N (P_U u) = 0 := Submodule.starProjection_apply_mem U u
      calc discreteGrad N (P_V u)
          = discreteGrad N (P_U u) + discreteGrad N (P_V u) := by rw [hPU_ker, zero_add]
        _ = discreteGrad N (P_U u + P_V u) := (map_add _ _ _).symm
        _ = discreteGrad N u := by rw [hdecomp]
    have hfid_nn : 0 ≤ discreteDataFidelity lam k f u := by
      rw [discreteDataFidelity_def]; positivity
    calc c_g * ‖P_V u‖
        ≤ ‖discreteGrad N (P_V u)‖ := hc_g (P_V u) (Submodule.starProjection_apply_mem V u)
      _ = ‖discreteGrad N u‖ := by rw [hgrad_eq]
      _ ≤ discreteSmoothedTV α (discreteGrad N u) := hnorm_tv _
      _ ≤ discreteRestorationEnergy α lam k f u := by
          rw [discreteRestorationEnergy_def]; linarith
  let μ : ℝ := ∑ r : Grid2D N, k r
  set E_val := discreteRestorationEnergy α lam k f
  have hcont : Continuous E_val :=
    (continuous_discreteDataFidelity lam k f).add
      ((continuous_discreteSmoothedTV α).comp (discreteGrad N).continuous)
  by_cases hμ : μ = 0
  · have hinv (u : ImageSpace N) : E_val (P_V u) = E_val u := by
      have hPU_ker : P_U u ∈ U := Submodule.starProjection_apply_mem U u
      have hK_PU : bccbBlurCLM k (P_U u) = 0 := by
        rw [bccbBlurCLM_apply_of_mem_ker_grad k hPU_ker, show ∑ r, k r = 0 from hμ, zero_smul]
      have hK_eq : bccbBlurCLM k (P_V u) = bccbBlurCLM k u := by
        calc bccbBlurCLM k (P_V u)
            = bccbBlurCLM k (P_U u) + bccbBlurCLM k (P_V u) := by rw [hK_PU, zero_add]
          _ = bccbBlurCLM k (P_U u + P_V u) := (map_add _ _ _).symm
          _ = bccbBlurCLM k u := by rw [hdecomp]
      have hG_eq : discreteGrad N (P_V u) = discreteGrad N u := by
        have h0 : discreteGrad N (P_U u) = 0 := hPU_ker
        calc discreteGrad N (P_V u)
            = discreteGrad N (P_U u) + discreteGrad N (P_V u) := by rw [h0, zero_add]
          _ = discreteGrad N (P_U u + P_V u) := (map_add _ _ _).symm
          _ = discreteGrad N u := by rw [hdecomp]
      simp only [E_val, discreteRestorationEnergy_def, discreteDataFidelity_def, hK_eq, hG_eq]
    let S : Set (ImageSpace N) := (V : Set (ImageSpace N)) ∩ {v | E_val v ≤ E_val 0}
    have h0S : (0 : ImageSpace N) ∈ S := ⟨V.zero_mem, le_refl (E_val 0)⟩
    have hS_closed : IsClosed S :=
      V.isClosed_of_finiteDimensional.inter (isClosed_le hcont continuous_const)
    have hS_bdd : IsBounded S := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨E_val 0 / c_g, fun v ⟨hvV, hvE⟩ ↦ ?_⟩
      have hPV_v : P_V v = v := Submodule.starProjection_eq_self_iff.mpr hvV
      have hbd : c_g * ‖v‖ ≤ E_val v := by simpa [E_val, hPV_v] using hV_bound v
      have hve : E_val v ≤ E_val 0 := hvE
      exact (le_div_iff₀ hc_g_pos).mpr (by linarith)
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    obtain ⟨uStar, _, hmin⟩ :=
      hS_comp.exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
    refine ⟨uStar, isMinOn_univ_iff.mpr fun u ↦ ?_⟩
    rw [← hinv u]
    by_cases hle : E_val (P_V u) ≤ E_val 0
    · exact hmin ⟨Submodule.starProjection_apply_mem V u, hle⟩
    · exact (hmin h0S).trans (le_of_not_ge hle)
  · have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
    let R_V : ℝ := E_val 0 / c_g
    let R_U : ℝ := (Real.sqrt (2 * E_val 0 / lam) + ‖f‖ + ‖bccbBlurCLM k‖ * R_V) / |μ|
    let S : Set (ImageSpace N) := {u | E_val u ≤ E_val 0}
    have h0S : (0 : ImageSpace N) ∈ S := le_refl (E_val 0)
    have hS_closed : IsClosed S := isClosed_le hcont continuous_const
    have hS_bdd : IsBounded S := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨R_U + R_V, fun u hu ↦ ?_⟩
      have huE : E_val u ≤ E_val 0 := hu
      have hbd_u : c_g * ‖P_V u‖ ≤ E_val u := hV_bound u
      have hPV_le : ‖P_V u‖ ≤ R_V := (le_div_iff₀ hc_g_pos).mpr (by linarith)
      have hE0_nn : 0 ≤ E_val 0 :=
        (add_nonneg (by rw [discreteDataFidelity_def]; positivity)
          (discreteSmoothedTV_nonneg α _)).trans huE
      have hK_le : ‖bccbBlurCLM k u - f‖ ≤ Real.sqrt (2 * E_val 0 / lam) := by
        have hsq : ‖bccbBlurCLM k u - f‖ ^ 2 ≤ 2 * E_val 0 / lam := by
          have h1 : (lam / 2) * ‖bccbBlurCLM k u - f‖ ^ 2 ≤ E_val 0 := by
            have htv_nn := discreteSmoothedTV_nonneg α (discreteGrad N u)
            have hue' : discreteDataFidelity lam k f u +
                discreteSmoothedTV α (discreteGrad N u) ≤ E_val 0 := huE
            rw [discreteDataFidelity_def] at hue'
            linarith
          exact (le_div_iff₀ hlam).mpr (by linarith)
        exact Real.le_sqrt_of_sq_le (by simpa [Real.sq_sqrt (by positivity)] using hsq)
      have hPU_ker : P_U u ∈ U := Submodule.starProjection_apply_mem U u
      have hK_PU : bccbBlurCLM k (P_U u) = μ • P_U u := bccbBlurCLM_apply_of_mem_ker_grad k hPU_ker
      have hμ_PU : ‖P_U u‖ * |μ| ≤ Real.sqrt (2 * E_val 0 / lam) + ‖f‖ + ‖bccbBlurCLM k‖ * R_V := by
        have hsum_K : bccbBlurCLM k (P_U u) + bccbBlurCLM k (P_V u) = bccbBlurCLM k u := by
          rw [← map_add, hdecomp]
        have h1 : μ • P_U u = (bccbBlurCLM k u - f) + f - bccbBlurCLM k (P_V u) := by
          rw [← hK_PU, ← hsum_K]; abel
        calc ‖P_U u‖ * |μ|
            = ‖μ • P_U u‖ := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
          _ = ‖(bccbBlurCLM k u - f) + f - bccbBlurCLM k (P_V u)‖ := by rw [h1]
          _ ≤ ‖(bccbBlurCLM k u - f) + f‖ + ‖bccbBlurCLM k (P_V u)‖ := norm_sub_le _ _
          _ ≤ ‖bccbBlurCLM k u - f‖ + ‖f‖ + ‖bccbBlurCLM k‖ * ‖P_V u‖ := by
                linarith [norm_add_le (bccbBlurCLM k u - f) f, (bccbBlurCLM k).le_opNorm (P_V u)]
          _ ≤ Real.sqrt (2 * E_val 0 / lam) + ‖f‖ + ‖bccbBlurCLM k‖ * R_V := by
                linarith [mul_le_mul_of_nonneg_left hPV_le (norm_nonneg (bccbBlurCLM k))]
      have hPU_le : ‖P_U u‖ ≤ R_U := (le_div_iff₀ hμ_pos).mpr hμ_PU
      calc ‖u‖ = ‖P_U u + P_V u‖ := by rw [hdecomp]
        _ ≤ ‖P_U u‖ + ‖P_V u‖ := norm_add_le _ _
        _ ≤ R_U + R_V := add_le_add hPU_le hPV_le
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    obtain ⟨uStar, _, hmin⟩ := hS_comp.exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
    refine ⟨uStar, isMinOn_univ_iff.mpr fun u ↦ ?_⟩
    by_cases hle : E_val u ≤ E_val 0
    · exact hmin hle
    · exact (hmin h0S).trans (le_of_not_ge hle)

/-- Bridge between `MonotoneOperator.zeroSet (chambollePockKKTOp ...)` and
`IsDiscreteSaddlePoint`. -/
theorem isDiscreteSaddlePoint_of_mem_zeroSet_kkt {N : ℕ} (α lam : ℝ)
    (k : Grid2D N → ℝ) (f : ImageSpace N)
    {zStar : WithLp 2 (ImageSpace N × GradFieldSpace N)}
    (hz : zStar ∈ MonotoneOperator.zeroSet
      (chambollePockKKTOp (discreteDataFidelityEReal lam k f)
        (discreteSmoothedTVDual α) (discreteGrad N))) :
    IsDiscreteSaddlePoint α lam k f zStar.ofLp.1 zStar.ofLp.2 := by
  obtain ⟨_, _, hGy_top, _, hDual, hPrimal⟩ :=
    isSaddlePoint_of_mem_zeroSet_chambollePockKKTOp hz
  set uStar := zStar.ofLp.1
  set pStar := zStar.ofLp.2
  have hpStar_mem : pStar ∈ dualUnitBall N := by
    by_contra hnot
    exact hGy_top (discreteSmoothedTVDual_of_notMem hnot)
  have hLag_coe (u : ImageSpace N) (p : GradFieldSpace N) (hp : p ∈ dualUnitBall N) :
      discreteDataFidelityEReal lam k f u + (⟪discreteGrad N u, p⟫_ℝ : EReal) -
        discreteSmoothedTVDual α p =
        (discreteSaddleLagrangian α lam k f u p : EReal) := by
    rw [discreteDataFidelityEReal_def, discreteSmoothedTVDual_of_mem hp,
      discreteSaddleLagrangian_eq_inner_grad, ← EReal.coe_add, ← EReal.coe_sub, sub_neg_eq_add]
  refine ⟨hpStar_mem, fun p hp ↦ ?_, fun u ↦ ?_⟩
  · have h := hDual p
    rwa [hLag_coe uStar p hp, hLag_coe uStar pStar hpStar_mem, EReal.coe_le_coe_iff] at h
  · have h := hPrimal u
    rwa [hLag_coe uStar pStar hpStar_mem, hLag_coe u pStar hpStar_mem, EReal.coe_le_coe_iff] at h

end Papers.arxiv_1605_09113
