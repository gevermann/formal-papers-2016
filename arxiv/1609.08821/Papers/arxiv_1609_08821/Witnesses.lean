module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cédric Herzet, Patrick Héas, Angélique Drémeau, "Model Reduction from Partial Observations",
arXiv:1609.08821 (v3), https://arxiv.org/abs/1609.08821. Original paper copyright (c) 2017 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1609_08821.Applications
public import Papers.arxiv_1609_08821.MainTheorem

/-!
# Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

This module provides concrete Hilbert-space witnesses and compiling statement-discrepancy
counterexamples for the formalization of Cédric Herzet, Patrick Héas, and Angélique Drémeau,
*Model Reduction from Partial Observations* (`arXiv:1609.08821v3`):

1. **Infinite-dimensional intended-domain witness for Theorem 1**:
   `Papers.arxiv_1609_08821.theorem1_infiniteDim_lp_inhabitation` instantiates the full hypothesis
   bundle and conclusion of Theorem 1 on $\ell^2(\mathbb{N}, \mathbb{R})$ with $0 < k < q < n$,
   strictly intermediate oblique singular value ($p = 1$, $q = 2$, $k^* = 2 < 3 = n$), infinite
   prior width $\kappa_2(\mathcal{M}_{\mathrm{prior}}) = \infty$, trivial second upper bound
   $\bar{\bar{\kappa}}_i = \infty$ for all $i \in \mathbb{N}$, and strictly finite posterior width
   $\kappa_2(\mathcal{M}_{\mathrm{post}}) \le \min(\bar{\kappa}_2, \bar{\bar{\kappa}}_2) < \infty$.
2. **Statement-discrepancy counterexamples** (detailed in `README.md` under
   `## Formalization Notes`):
   - `Papers.arxiv_1609_08821.errata_alg2_step5_scaling_counterexample`: on $\mathbb{R}^3$, Step 5
     of Algorithm 2 with squared-norm scaling $\gamma(1 - \pi^2)$ exceeds the residual ellipsoid
     budget and exits $\mathcal{M}_{\mathrm{prior}} \cap H_h$.
   - `Papers.arxiv_1609_08821.errata_section4_3_deviation_sqrt_counterexample`: on $\mathbb{R}^2$,
     omitting the square root on the residual budget in the prose maximum-deviation expression of
     Section 4.3 yields a value strictly larger than the true maximum Euclidean deviation.
   - `Papers.arxiv_1609_08821.errata_section4_5_onb_counterexample`: on $\mathbb{R}^3$, the union
     $\{v_j^*\}_{j=1}^n \cup \{\phi_j\}_{j=p+1}^q \cup \{w_j^*\}_{j=q+1}^m$ in Section 4.5 is not
     pairwise orthogonal when $p < q$, whereas replacing $\{v_j^*\}_{j=1}^n$ by $\{w_j^*\}_{j=1}^m$
     and $\{w_j^*\}_{j=q+1}^m$ by $\{v_j^*\}_{j=q+1}^n$ (`orthogonalInfOrthogonalBasisVec`) yields
     an orthonormal basis of $(V^\perp \cap W^\perp)^\perp$.
   - `Papers.arxiv_1609_08821.errata_section4_5_minkowski_counterexample`: on $\mathbb{R}^3$,
     equality of dimensions $\dim V = \dim W$ alone does not suffice for the Minkowski-sum
     decomposition $\mathcal{M}_{\mathrm{post}} = \hat{\mathcal{M}} + \mathcal{E}_0$ when
     $q < \dim W$.
   - `Papers.arxiv_1609_08821.errata_appendixB_inverse_source_counterexample`: on $\mathbb{R}^2$,
     choosing source vector $\mathbf{s} = \mathbf{A}^{-1}\mathbf{h}$ in a coercive symmetric
     discrete Galerkin problem fails to recover $\mathbf{h}$, whereas
     $\mathbf{s} = \mathbf{A}\mathbf{h}$
     recovers $\mathbf{h}$.
   - `Papers.arxiv_1609_08821.errata_lemma2_infiniteDim_counterexample`: on
     $\ell^2(\mathbb{N}, \mathbb{R})$, two closed infinite-dimensional subspaces $X, Y$ can satisfy
     $Y \cap X^\perp = \{0\}$ while $P_Y(X) \subsetneq Y$, showing that Lemma 2 relies on a
     closed-range condition such as finite-dimensionality of $X$.

## Main declarations

* `Papers.arxiv_1609_08821.theorem1_infiniteDim_lp_inhabitation`
* `Papers.arxiv_1609_08821.errata_alg2_step5_scaling_counterexample`
* `Papers.arxiv_1609_08821.errata_section4_3_deviation_sqrt_counterexample`
* `Papers.arxiv_1609_08821.errata_section4_5_onb_counterexample`
* `Papers.arxiv_1609_08821.errata_section4_5_minkowski_counterexample`
* `Papers.arxiv_1609_08821.errata_appendixB_inverse_source_counterexample`
* `Papers.arxiv_1609_08821.errata_lemma2_infiniteDim_counterexample`

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Section 6 (Theorem 1, Equations (42)–(43)): `theorem1_infiniteDim_lp_inhabitation`.
* Section 4.3 (Algorithm 2 Step 5 at line 599; prose maximum deviation at line 679):
  `errata_alg2_step5_scaling_counterexample`, `errata_section4_3_deviation_sqrt_counterexample`.
* Section 4.5 (line 850 and Equation (31) at lines 888–892):
  `errata_section4_5_onb_counterexample`, `errata_section4_5_minkowski_counterexample`.
* Appendix A.1 (Lemma 2 at line 1776): `errata_lemma2_infiniteDim_counterexample`.
* Appendix B (lines 2045–2046): `errata_appendixB_inverse_source_counterexample`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators Matrix ENNReal lp

namespace Papers.arxiv_1609_08821

/-! ### Private Helpers for Concrete Witnesses -/

private theorem oblique_span_pair_counts {d : ℕ} {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁)
    {V W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hV : V = Submodule.span ℝ {EuclideanSpace.basisFun (Fin d) ℝ i₀})
    (hW : W = Submodule.span ℝ
      {(Real.sqrt 2)⁻¹ •
        (EuclideanSpace.basisFun (Fin d) ℝ i₀ + EuclideanSpace.basisFun (Fin d) ℝ i₁)}) :
    Module.finrank ℝ V = 1 ∧
      Module.finrank ℝ W = 1 ∧
      unitSVCount V W = 0 ∧
      posSVCount V W = 1 := by
  subst hV hW
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e0 : EuclideanSpace ℝ (Fin d) := b i₀
  let e1 : EuclideanSpace ℝ (Fin d) := b i₁
  let w0 : EuclideanSpace ℝ (Fin d) := (Real.sqrt 2)⁻¹ • (e0 + e1)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {e0}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {w0}
  have hb (i j : Fin d) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  have he0_ne : e0 ≠ 0 := b.orthonormal.linearIndependent.ne_zero i₀
  have hsqrt_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
  have hw0_e0 : ⟪w0, e0⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    simp [w0, e0, e1, inner_add_left, real_inner_smul_left, hb, hne.symm]
  have hw0_e1 : ⟪w0, e1⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    simp [w0, e0, e1, inner_add_left, real_inner_smul_left, hb, hne]
  have hw0_ne : w0 ≠ 0 := fun h0 ↦ hsqrt_ne (by rw [← hw0_e0, h0, inner_zero_left])
  have hV_dim : Module.finrank ℝ V = 1 := finrank_span_singleton he0_ne
  have hW_dim : Module.finrank ℝ W = 1 := finrank_span_singleton hw0_ne
  have hWV_bot : W ⊓ V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxV⟩
    rcases Submodule.mem_span_singleton.mp hxW with ⟨c1, rfl⟩
    rcases Submodule.mem_span_singleton.mp hxV with ⟨c2, hc2⟩
    have h1 : c1 * ⟪w0, e1⟫_ℝ = c2 * ⟪e0, e1⟫_ℝ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, hc2]
    have he0_e1 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, hb, hne]
    rw [hw0_e1, he0_e1, mul_zero] at h1
    simp [(mul_eq_zero.mp h1).resolve_right hsqrt_ne]
  have hWpV_bot : Wᗮ ⊓ V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxWp, hxV⟩
    rcases Submodule.mem_span_singleton.mp hxV with ⟨c2, rfl⟩
    have hinner := (Submodule.mem_orthogonal W (c2 • e0)).mp hxWp w0 (Submodule.subset_span rfl)
    rw [real_inner_smul_right, hw0_e0] at hinner
    simp [(mul_eq_zero.mp hinner).resolve_right hsqrt_ne]
  have hp : unitSVCount V W = 0 := by
    rw [unitSVCount_eq_finrank_inf, hWV_bot, finrank_bot]
  have hq : posSVCount V W = 1 := by
    have hsub := finrank_sub_posSVCount_eq_finrank_inf_orthogonal V W
    rw [hV_dim, hWpV_bot, finrank_bot] at hsub
    have hle := posSVCount_le_finrank_left V W
    omega
  exact ⟨hV_dim, hW_dim, hp, hq⟩

private lemma orthonormal_lp_single :
    Orthonormal ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

private lemma aleph0_le_rank_orthogonal_lp (W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    [FiniteDimensional ℝ W] :
    Cardinal.aleph0 ≤ Module.rank ℝ (Wᗮ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have hrank_inf : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hcard := orthonormal_lp_single.linearIndependent.cardinal_le_rank
    rwa [Cardinal.mk_nat] at hcard
  have htop : W ⊔ Wᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hsum := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [htop, rank_top, W.isOrtho_orthogonal_right.disjoint.eq_bot, rank_bot, add_zero] at hsum
  have hW_lt : Module.rank ℝ W < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ W
  by_contra hlt
  push Not at hlt
  have hadd_lt :
      Module.rank ℝ W + Module.rank ℝ (Wᗮ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) <
        Cardinal.aleph0 :=
    Cardinal.add_lt_aleph0 hW_lt hlt
  rw [← hsum] at hadd_lt
  exact hadd_lt.not_ge hrank_inf

private lemma lp_oblique_triple_inf_and_proj
    {e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (he : Orthonormal ℝ e)
    {vfam : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 2} {wfam : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2}
    (hv0 : vfam 0 = e 0) (hv1 : vfam 1 = (3 / 5 : ℝ) • e 1 + (4 / 5 : ℝ) • e 2)
    (hv2 : vfam 2 = e 3) (hw0 : wfam 0 = e 0) (hw1 : wfam 1 = e 1)
    {U V W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)} [W.HasOrthogonalProjection]
    (hU : U = Submodule.span ℝ {e 0})
    (hV : V = Submodule.span ℝ (Set.range vfam))
    (hW : W = Submodule.span ℝ (Set.range wfam)) :
    W ⊓ V = U ∧ V.map W.starProjection.toLinearMap = W := by
  subst hU hV hW
  have he_ij (i j : ℕ) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp he i j
  have hUV : Submodule.span ℝ {e 0} ≤ Submodule.span ℝ (Set.range vfam) :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨0, hv0⟩)
  have hUW : Submodule.span ℝ {e 0} ≤ Submodule.span ℝ (Set.range wfam) :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨0, hw0⟩)
  refine ⟨le_antisymm ?_ (le_inf hUW hUV), ?_⟩
  · intro x ⟨hxW, hxV⟩
    have hV_rel : (4 / 5 : ℝ) * ⟪e 1, x⟫_ℝ - (3 / 5 : ℝ) * ⟪e 2, x⟫_ℝ = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxV
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv0, hv1, hv2,
            inner_add_right, real_inner_smul_right, he_ij] <;> norm_num
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, inner_add_right]; linarith
      · intro c a _ ha; rw [real_inner_smul_right, real_inner_smul_right]; linear_combination c * ha
    have hW_rel : ⟪e 2, x⟫_ℝ = 0 ∧ x - ⟪e 0, x⟫_ℝ • e 0 - ⟪e 1, x⟫_ℝ • e 1 = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
      · rintro _ ⟨j, rfl⟩
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, hw0, hw1, he_ij, Nat.reduceEqDiff, ↓reduceIte,
            one_smul, zero_smul, sub_self, sub_zero, and_self]
      · simp
      · intro a b _ _ ha hb
        refine ⟨by rw [inner_add_right, ha.1, hb.1, add_zero], ?_⟩
        rw [inner_add_right, inner_add_right, add_smul, add_smul]
        calc
          a + b - (⟪e 0, a⟫_ℝ • e 0 + ⟪e 0, b⟫_ℝ • e 0) - (⟪e 1, a⟫_ℝ • e 1 + ⟪e 1, b⟫_ℝ • e 1) =
              (a - ⟪e 0, a⟫_ℝ • e 0 - ⟪e 1, a⟫_ℝ • e 1) +
                (b - ⟪e 0, b⟫_ℝ • e 0 - ⟪e 1, b⟫_ℝ • e 1) := by abel
          _ = 0 := by rw [ha.2, hb.2, add_zero]
      · intro c a _ ha
        refine ⟨by rw [real_inner_smul_right, ha.1, mul_zero], ?_⟩
        rw [real_inner_smul_right, real_inner_smul_right, mul_smul, mul_smul]
        calc
          c • a - c • ⟪e 0, a⟫_ℝ • e 0 - c • ⟪e 1, a⟫_ℝ • e 1 =
              c • (a - ⟪e 0, a⟫_ℝ • e 0 - ⟪e 1, a⟫_ℝ • e 1) := by rw [smul_sub, smul_sub]
          _ = 0 := by rw [ha.2, smul_zero]
    have hx1 : ⟪e 1, x⟫_ℝ = 0 := by linarith [hW_rel.1]
    have hx_eq : x = ⟪e 0, x⟫_ℝ • e 0 := by
      have hsub := hW_rel.2
      rw [hx1, zero_smul, sub_zero, sub_eq_zero] at hsub
      exact hsub
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine le_antisymm
      (by rintro _ ⟨v, -, rfl⟩; exact Submodule.starProjection_apply_mem _ v) ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [Fin.zero_eta, hw0]
      refine ⟨e 0, Submodule.subset_span ⟨0, hv0⟩, ?_⟩
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨0, hw0⟩)
    · simp only [Fin.mk_one, hw1]
      refine ⟨(5 / 3 : ℝ) • vfam 1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), ?_⟩
      have he1_W : e 1 ∈ Submodule.span ℝ (Set.range wfam) := Submodule.subset_span ⟨1, hw1⟩
      have he2_Wp : e 2 ∈ (Submodule.span ℝ (Set.range wfam))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [hw0, hw1, he_ij]
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
      rw [hv1, smul_add, smul_smul, smul_smul, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul]
      change ((5 / 3 : ℝ) * (3 / 5 : ℝ)) •
          (Submodule.span ℝ (Set.range wfam)).starProjection (e 1) +
        ((5 / 3 : ℝ) * (4 / 5 : ℝ)) •
          (Submodule.span ℝ (Set.range wfam)).starProjection (e 2) = e 1
      rw [Submodule.starProjection_eq_self_iff.mpr he1_W,
        (Submodule.starProjection_apply_eq_zero_iff _).mpr he2_Wp]
      norm_num

/-! ### Infinite-Dimensional Hilbert-Space Non-Vacuity Witness -/

/-- On the infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$, there exist
nested finite-dimensional prior subspaces $U \le V$ of dimensions $1$ and $3$, an observation
subspace $W$ of dimension $2$ with unit singular-value count $p = 1$, positive singular-value count
$q = 2$, and threshold dimension $k^* = 2$, together with a nonempty target set
$M \subseteq \Sigma \cap \mathcal{M}_{\mathrm{prior}}$ ($\epsilon = 1/10$, $\hat{\epsilon} = 1$),
such that the posterior Kolmogorov $2$-width satisfies the joint theoretical upper bound, the
second theoretical bound $\bar{\bar{\kappa}}_i$ equals $\infty$ at every dimension $i$, the
prior-only $2$-width equals $\infty$, and the posterior $2$-width is strictly finite. -/
theorem theorem1_infiniteDim_lp_inhabitation :
    ∃ (U V W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : FiniteDimensional ℝ V) (_ : FiniteDimensional ℝ W)
      (M : Set (lp (fun _ : ℕ ↦ ℝ) 2)),
      U ≤ V ∧
      Module.finrank ℝ U = 1 ∧
      Module.finrank ℝ V = 3 ∧
      Module.finrank ℝ W = 2 ∧
      unitSVCount V W = 1 ∧
      posSVCount V W = 2 ∧
      kStar V W U = 2 ∧
      M.Nonempty ∧
      M ⊆ degenerateEllipsoid U (1 / 10 : ℝ) ∩ degenerateEllipsoid V (1 : ℝ) ∧
      ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V (1 : ℝ)) M) 2 ≤
        min (kwUpperBound1 V W U (1 / 10 : ℝ) (1 : ℝ) 2)
          (kwUpperBound2 W U (1 / 10 : ℝ) 2) ∧
      (∀ i : ℕ, kwUpperBound2 W U (1 / 10 : ℝ) i = ⊤) ∧
      ekolmogorovWidth (degenerateEllipsoid V (1 : ℝ)) 2 = ⊤ ∧
      ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V (1 : ℝ)) M) 2 < ⊤ := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_orth : Orthonormal ℝ e := orthonormal_lp_single
  have he_ij (i j : ℕ) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp he_orth i j
  let v0 : lp (fun _ : ℕ ↦ ℝ) 2 := e 0
  let v1 : lp (fun _ : ℕ ↦ ℝ) 2 := (3 / 5 : ℝ) • e 1 + (4 / 5 : ℝ) • e 2
  let v2 : lp (fun _ : ℕ ↦ ℝ) 2 := e 3
  let vfam : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 2
    | 0 => v0
    | 1 => v1
    | 2 => v2
  let wfam : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2
    | 0 => e 0
    | 1 => e 1
  let U : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {v0}
  let V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ (Set.range vfam)
  let W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ (Set.range wfam)
  have hVfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hUV : U ≤ V := Submodule.span_mono (by rintro _ rfl; exact ⟨0, rfl⟩)
  have hv_orth : Orthonormal ℝ vfam := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [vfam, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v0, v1, v2,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he_ij] <;> norm_num
  have hw_orth : Orthonormal ℝ wfam := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [wfam, Fin.zero_eta, Fin.mk_one, he_ij] <;> norm_num
  have hU_dim : Module.finrank ℝ U = 1 :=
    finrank_span_singleton (he_orth.linearIndependent.ne_zero 0)
  have hV_dim : Module.finrank ℝ V = 3 := by
    dsimp only [V]
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hW_dim : Module.finrank ℝ W = 2 := by
    dsimp only [W]
    rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin]
  obtain ⟨hWV_eq_U, hPW_V⟩ :=
    lp_oblique_triple_inf_and_proj he_orth rfl rfl rfl rfl rfl
      (U := U) (V := V) (W := W) rfl rfl rfl
  have hp : unitSVCount V W = 1 := by
    rw [unitSVCount_eq_finrank_inf, hWV_eq_U, hU_dim]
  have hq : posSVCount V W = 2 := by
    rw [posSVCount_eq_finrank_map_starProjection, hPW_V, hW_dim]
  have hkstar : kStar V W U = 2 := by
    rw [kStar_def, hV_dim, hU_dim, hq]; norm_num
  have hWp_inf : Cardinal.aleph0 ≤ Module.rank ℝ (Wᗮ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    aleph0_le_rank_orthogonal_lp W
  let M : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    degenerateEllipsoid U (1 / 10 : ℝ) ∩ degenerateEllipsoid V (1 : ℝ)
  have hM_ne : M.Nonempty :=
    ⟨0, coe_subset_degenerateEllipsoid U (by norm_num) U.zero_mem,
      coe_subset_degenerateEllipsoid V (by norm_num) V.zero_mem⟩
  refine ⟨U, V, W, hVfin, hWfin, M, hUV, hU_dim, hV_dim, hW_dim, hp, hq, hkstar, hM_ne,
    Set.Subset.rfl,
    ekolmogorovWidth_posterior_le_min V W hUV (by norm_num) (by norm_num) Set.Subset.rfl 2,
    ?_, ?_, ?_⟩
  · intro i
    rw [kwUpperBound2_def, ite_eq_left]
    exact (Cardinal.natCast_lt_aleph0 (n := i)).trans_le (hWp_inf.trans le_add_self)
  · rw [ekolmogorovWidth_degenerateEllipsoid V (by norm_num : (0 : ℝ) ≤ 1) 2, hV_dim]
    norm_num
  · refine (ekolmogorovWidth_posterior_le_kwUpperBound1 V W hUV (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (0 : ℝ) ≤ 1) (M := M) Set.Subset.rfl 2).trans_lt ?_
    rw [kwUpperBound1_def, hkstar, hV_dim, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ENNReal.ofReal_lt_top

/-! ### Statement-Discrepancy Counterexamples -/

/-- On $\mathbb{R}^3$, there exist one-dimensional subspaces $V$ and $W$ with $p = 0$ and $q = 1$,
coefficients $b$ satisfying $\sum_{j=p}^{q-1} b_j^2 = \gamma \pi$, and a residual vector
$z \in W^\perp \cap V^\perp$ satisfying $\|z\|^2 = \gamma(1 - \pi^2)$ for $\pi = 1/2 \in [0, 1]$
and $\gamma = 1 \le R_0$, such that the resulting sample `algSampling1Sample V W 0 b 0 z` falls
outside `degenerateEllipsoid V 1 ∩ obsFiber W 0`. -/
theorem errata_alg2_step5_scaling_counterexample :
    ∃ (V W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (b : ℕ → ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ V = 1 ∧
      Module.finrank ℝ W = 1 ∧
      posSVCount V W = 1 ∧
      unitSVCount V W = 0 ∧
      (1 : ℝ) ≤ ellipsoidRadiusSq V W 1 0 ∧
      z ∈ Wᗮ ⊓ Vᗮ ∧
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) = 1 * (1 / 2 : ℝ) ∧
      ‖z‖ ^ 2 = 1 * (1 - (1 / 2 : ℝ) ^ 2) ∧
      algSampling1Sample V W 0 b 0 z ∉ degenerateEllipsoid V 1 ∩ obsFiber W 0 := by
  let b3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let e0 : EuclideanSpace ℝ (Fin 3) := b3 0
  let e1 : EuclideanSpace ℝ (Fin 3) := b3 1
  let e2 : EuclideanSpace ℝ (Fin 3) := b3 2
  let w0 : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 2)⁻¹ • (e0 + e1)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e0}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {w0}
  obtain ⟨hV_dim, hW_dim, hp, hq⟩ := oblique_span_pair_counts (d := 3) (i₀ := 0) (i₁ := 1)
    (by decide) (V := V) (W := W) rfl rfl
  have hb3 (i j : Fin 3) : ⟪b3 i, b3 j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b3.orthonormal i j
  let b : ℕ → ℝ := fun _ ↦ Real.sqrt (1 / 2)
  let z : EuclideanSpace ℝ (Fin 3) := Real.sqrt (3 / 4) • e2
  have hz_mem : z ∈ Wᗮ ⊓ Vᗮ := by
    refine ⟨(Submodule.mem_orthogonal W z).mpr fun w hw ↦ ?_,
      (Submodule.mem_orthogonal V z).mpr fun v hv ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hw with ⟨c1, rfl⟩
      simp [w0, z, e0, e1, e2, inner_add_left, real_inner_smul_left, real_inner_smul_right, hb3]
    · rcases Submodule.mem_span_singleton.mp hv with ⟨c1, rfl⟩
      simp [z, e0, e2, real_inner_smul_left, real_inner_smul_right, hb3]
  have hb_sum :
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) = 1 * (1 / 2 : ℝ) := by
    rw [hp, hq, Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton]
    dsimp only [b]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hz_norm : ‖z‖ ^ 2 = 1 * (1 - (1 / 2 : ℝ) ^ 2) := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), b3.orthonormal.1 2, mul_one,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hrad_ge : (1 : ℝ) ≤ ellipsoidRadiusSq V W 1 0 := by
    rw [ellipsoidRadiusSq_zero]; norm_num
  refine ⟨V, W, b, z, hV_dim, hW_dim, hq, hp, hrad_ge, hz_mem, hb_sum, hz_norm, ?_⟩
  intro hmem
  have hnorm_le : ‖Vᗮ.starProjection (algSampling1Sample V W 0 b 0 z)‖ ≤ 1 :=
    (mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection V 1 _).mp hmem.1
  have hsq_le :
      ‖Vᗮ.starProjection
        (ellipsoidCenter V W 0 +
          (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
              (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
           (∑ j ∈ Finset.univ.filter
              (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
              (0 : Fin (Module.finrank ℝ V) → ℝ) j •
                ((suitableRightBasis V W j : V) : EuclideanSpace ℝ (Fin 3))) + z))‖ ^ 2 ≤
        1 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [norm_sq_starProjection_orthogonal_center_add V W 0 b 0 z hz_mem] at hsq_le
  simp only [inner_zero_right, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at hsq_le
  rw [hb_sum, hz_norm] at hsq_le
  norm_num at hsq_le

/-- On $\mathbb{R}^2$, there exist one-dimensional subspaces $V$ and $W$ with $p = 0$ and
$q = \dim V = 1$ such that the sharp maximum Euclidean norm on `ellipsoidDeviation V W 2 0` equals
$(\lambda_0)^{-1}\sqrt{R_0}$ and differs strictly from the un-rooted expression
$(\lambda_0)^{-1} R_0$. -/
theorem errata_section4_3_deviation_sqrt_counterexample :
    ∃ V W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ V = 1 ∧
      Module.finrank ℝ W = 1 ∧
      posSVCount V W = 1 ∧
      unitSVCount V W = 0 ∧
      (∀ y ∈ ellipsoidDeviation V W 2 0,
        ‖y‖ ≤ (crossSingularValue V W 0)⁻¹ * Real.sqrt (ellipsoidRadiusSq V W 2 0)) ∧
      (∃ y ∈ ellipsoidDeviation V W 2 0,
        ‖y‖ = (crossSingularValue V W 0)⁻¹ * Real.sqrt (ellipsoidRadiusSq V W 2 0)) ∧
      (crossSingularValue V W 0)⁻¹ * Real.sqrt (ellipsoidRadiusSq V W 2 0) ≠
        (crossSingularValue V W 0)⁻¹ * ellipsoidRadiusSq V W 2 0 := by
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {b2 0}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℝ {(Real.sqrt 2)⁻¹ • (b2 0 + b2 1)}
  obtain ⟨hV_dim, hW_dim, hp, hq⟩ := oblique_span_pair_counts (d := 2) (i₀ := 0) (i₁ := 1)
    (by decide) (V := V) (W := W) rfl rfl
  have hrad : ellipsoidRadiusSq V W 2 0 = 4 := by
    rw [ellipsoidRadiusSq_zero]; norm_num
  have hmax := ellipsoidDeviation_maxNorm_eq_of_eq_finrank V W
    (hq.trans hV_dim.symm) (by omega) (by rw [hrad]; norm_num : 0 ≤ ellipsoidRadiusSq V W 2 0)
  have hpos_sv : 0 < crossSingularValue V W 0 :=
    (crossSingularValue_pos_iff V W).mpr (by omega)
  refine ⟨V, W, hV_dim, hW_dim, hq, hp, ?_, ?_, ?_⟩
  · rw [hq] at hmax; exact hmax.1
  · rw [hq] at hmax; exact hmax.2
  · rw [hrad]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    intro heq
    have hinv_pos : 0 < (crossSingularValue V W 0)⁻¹ := inv_pos.mpr hpos_sv
    linarith

/-- On $\mathbb{R}^3$, there exist one-dimensional subspaces $V$ and $W$ with $p = 0$ and $q = 1$
for which the principal-axis vector $\phi_0 \in W^\perp$ is distinct from and non-orthogonal to the
right singular vector $v_0^* \in V$ ($\langle \phi_0, v_0^* \rangle \neq 0$), so any family
containing both $v_0^*$ and $\phi_0$ fails to be pairwise orthogonal, whereas
`orthogonalInfOrthogonalBasisVec V W` forms an orthonormal basis of $(V^\perp \cap W^\perp)^\perp$.
-/
theorem errata_section4_5_onb_counterexample :
    ∃ (V W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (hV_pos : 0 < Module.finrank ℝ V),
      Module.finrank ℝ V = 1 ∧
      Module.finrank ℝ W = 1 ∧
      unitSVCount V W = 0 ∧
      posSVCount V W = 1 ∧
      ellipsoidAxis V W 0 ≠
        ((suitableRightBasis V W ⟨0, hV_pos⟩ : V) : EuclideanSpace ℝ (Fin 3)) ∧
      ⟪ellipsoidAxis V W 0,
        ((suitableRightBasis V W ⟨0, hV_pos⟩ : V) : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≠ 0 ∧
      Orthonormal ℝ (orthogonalInfOrthogonalBasisVec V W) ∧
      Submodule.span ℝ (Set.range (orthogonalInfOrthogonalBasisVec V W)) = (Vᗮ ⊓ Wᗮ)ᗮ := by
  let b3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {b3 0}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ {(Real.sqrt 2)⁻¹ • (b3 0 + b3 1)}
  obtain ⟨hV_dim, hW_dim, hp, hq⟩ := oblique_span_pair_counts (d := 3) (i₀ := 0) (i₁ := 1)
    (by decide) (V := V) (W := W) rfl rfl
  have hV_pos : 0 < Module.finrank ℝ V := by omega
  have hW_pos : 0 < Module.finrank ℝ W := by omega
  have hpos_sv : 0 < crossSingularValue V W 0 :=
    (crossSingularValue_pos_iff V W).mpr (by omega)
  have hinner :
      ⟪ellipsoidAxis V W 0,
        ((suitableRightBasis V W ⟨0, hV_pos⟩ : V) : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        Real.sqrt (1 - crossSingularValue V W 0 ^ 2) := by
    rw [inner_ellipsoidAxis_suitableRightBasis V W (by omega) (by omega) ⟨0, hV_pos⟩,
      ite_eq_left rfl]
  have hsqrt_pos : 0 < Real.sqrt (1 - crossSingularValue V W 0 ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_crossSingularValue_sq_pos V W (by omega))
  have hne_vec :
      ellipsoidAxis V W 0 ≠
        ((suitableRightBasis V W ⟨0, hV_pos⟩ : V) : EuclideanSpace ℝ (Fin 3)) := by
    intro heq
    have hproj0 : W.starProjection (ellipsoidAxis V W 0) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W).mpr
        (ellipsoidAxis_mem_orthogonal V W (by omega) (by omega))
    rw [heq, starProjection_suitableRightBasis V W ⟨0, hV_pos⟩, dite_eq_left hW_pos] at hproj0
    have hw_norm :
        ‖((suitableLeftBasis V W ⟨0, hW_pos⟩ : W) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      (Submodule.norm_coe _).trans ((suitableLeftBasis V W).orthonormal.1 ⟨0, hW_pos⟩)
    have hnorm0 := congrArg norm hproj0
    rw [norm_smul, Real.norm_of_nonneg hpos_sv.le, hw_norm, mul_one, norm_zero] at hnorm0
    exact hpos_sv.ne' hnorm0
  exact ⟨V, W, hV_pos, hV_dim, hW_dim, hp, hq, hne_vec,
    by rw [hinner]; exact hsqrt_pos.ne',
    orthonormal_orthogonalInfOrthogonalBasisVec V W,
    span_orthogonalInfOrthogonalBasisVec V W⟩

/-- On $\mathbb{R}^3$, there exist subspaces $V$ and $W$ of equal dimension
$\dim V = \dim W = 1$ with $q = 0$ and a nonempty subset
$M \subseteq \mathcal{M}_{\mathrm{prior}} = \{x : \mathrm{dist}(x, V) \le 1\}$ such that the
posterior manifold $\mathcal{M}_{\mathrm{post}}$ does not equal the Minkowski sum
$\{h_{\mathrm{center}}(h) + y : h \in M,\, y \in \mathcal{E}_0\}$. -/
theorem errata_section4_5_minkowski_counterexample :
    ∃ (V W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (M : Set (EuclideanSpace ℝ (Fin 3))),
      M.Nonempty ∧
      M ⊆ degenerateEllipsoid V 1 ∧
      Module.finrank ℝ V = 1 ∧
      Module.finrank ℝ W = 1 ∧
      Module.finrank ℝ V = Module.finrank ℝ W ∧
      posSVCount V W = 0 ∧
      posteriorManifold W (degenerateEllipsoid V 1) M ≠
        {x : EuclideanSpace ℝ (Fin 3) |
          ∃ h ∈ M, ∃ y ∈ ellipsoidDeviation V W 1 0, x = ellipsoidCenter V W h + y} := by
  let b3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let e0 : EuclideanSpace ℝ (Fin 3) := b3 0
  let e1 : EuclideanSpace ℝ (Fin 3) := b3 1
  let e2 : EuclideanSpace ℝ (Fin 3) := b3 2
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e0}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e1}
  let M : Set (EuclideanSpace ℝ (Fin 3)) := {e1}
  have hb3 (i j : Fin 3) : ⟪b3 i, b3 j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b3.orthonormal i j
  have hV_dim : Module.finrank ℝ V = 1 :=
    finrank_span_singleton (b3.orthonormal.linearIndependent.ne_zero 0)
  have hW_dim : Module.finrank ℝ W = 1 :=
    finrank_span_singleton (b3.orthonormal.linearIndependent.ne_zero 1)
  have he1_Vp : e1 ∈ Vᗮ := (Submodule.mem_orthogonal V e1).mpr fun v hv ↦ by
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    simp [e0, e1, real_inner_smul_left, hb3]
  have he2_Vp : e2 ∈ Vᗮ := (Submodule.mem_orthogonal V e2).mpr fun v hv ↦ by
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    simp [e0, e2, real_inner_smul_left, hb3]
  have he2_Wp : e2 ∈ Wᗮ := (Submodule.mem_orthogonal W e2).mpr fun w hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    simp [e1, e2, real_inner_smul_left, hb3]
  have hVW_ortho : V ⟂ W := Submodule.isOrtho_iff_le.mpr <|
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((Submodule.mem_orthogonal W e0).mpr fun w hw ↦ by
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        simp [e0, e1, real_inner_smul_left, hb3]))
  obtain ⟨hp, hq, -, -⟩ := kwUpperBound1_of_isOrtho V W ⊥ hVW_ortho 0 1 0
  have hM_sub : M ⊆ degenerateEllipsoid V 1 := by
    rintro _ rfl
    rw [mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection]
    exact (Vᗮ.norm_starProjection_apply_le e1).trans_eq (b3.orthonormal.1 1)
  refine ⟨V, W, M, ⟨e1, rfl⟩, hM_sub, hV_dim, hW_dim, hV_dim.trans hW_dim.symm, hq, ?_⟩
  intro hEq
  have hcenter_e1 : ellipsoidCenter V W e1 = e1 :=
    (ellipsoidCenter_unique V W e1 e1
      (Submodule.mem_sup_right ⟨Submodule.subset_span rfl, he1_Vp⟩) rfl).symm
  have he2_dev : e2 ∈ ellipsoidDeviation V W 1 0 := by
    rw [ellipsoidDeviation_def]
    refine ⟨0, 0, e2, ⟨he2_Wp, he2_Vp⟩, ?_, ?_⟩
    · rw [hp, hq, Finset.Ico_self, Finset.sum_empty, zero_add, b3.orthonormal.1 2,
        ellipsoidRadiusSq_zero]
    · simp [hp, hq]
  have hmem_rhs : e1 + e2 ∈
      {x : EuclideanSpace ℝ (Fin 3) |
        ∃ h ∈ M, ∃ y ∈ ellipsoidDeviation V W 1 0, x = ellipsoidCenter V W h + y} :=
    ⟨e1, rfl, e2, he2_dev, by rw [hcenter_e1]⟩
  rw [← hEq] at hmem_rhs
  have hprior : e1 + e2 ∈ degenerateEllipsoid V 1 :=
    posteriorManifold_subset_prior W (degenerateEllipsoid V 1) M hmem_rhs
  have hnorm_le : ‖Vᗮ.starProjection (e1 + e2)‖ ≤ 1 :=
    (mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection V 1 (e1 + e2)).mp hprior
  rw [Submodule.starProjection_eq_self_iff.mpr (Vᗮ.add_mem he1_Vp he2_Vp)] at hnorm_le
  have hsq_le : ‖e1 + e2‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have he12_orth : ⟪e1, e2⟫_ℝ = 0 := by simp [e1, e2, hb3]
  rw [norm_add_sq_real, b3.orthonormal.1 1, b3.orthonormal.1 2, he12_orth] at hsq_le
  norm_num at hsq_le

/-- On the finite-element Hilbert space $\mathbb{R}^2$ with its standard orthonormal basis
$\varphi$, there exists a symmetric, coercive bilinear form $a$ whose stiffness matrix is
$\mathrm{diag}(2, 3)$ (hence invertible) such that for $\mathbf{h} = (1, 1)^\top$, setting
$\mathbf{s}_{\mathrm{bad}} = \mathbf{A}^{-1}\mathbf{h}$ does not yield $\sum_j h_j \varphi_j$ as a
weak solution of $a(h_{\mathrm{sol}}, h') = \langle s_{\mathrm{bad}}, h' \rangle$, whereas setting
$\mathbf{s}_{\mathrm{good}} = \mathbf{A}\mathbf{h}$ recovers $\sum_j h_j \varphi_j$ as a weak
solution. -/
theorem errata_appendixB_inverse_source_counterexample :
    let φ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    let hvec : Fin 2 → ℝ := ![1, 1]
    ∃ a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      (∀ u v, a u v = a v u) ∧
      (∀ u, u ≠ 0 → 0 < a u u) ∧
      galerkinStiffnessMatrix a φ = Matrix.diagonal ![2, 3] ∧
      IsUnit (galerkinStiffnessMatrix a φ).det ∧
      (let svec_bad := (galerkinStiffnessMatrix a φ)⁻¹ *ᵥ hvec
       let b_bad := (innerSL ℝ (∑ j : Fin 2, svec_bad j • φ j)).toLinearMap
       ¬ ∀ h' : EuclideanSpace ℝ (Fin 2), a (∑ j : Fin 2, hvec j • φ j) h' = b_bad h') ∧
      (let svec_good := galerkinStiffnessMatrix a φ *ᵥ hvec
       let b_good := (innerSL ℝ (∑ j : Fin 2, svec_good j • φ j)).toLinearMap
       ∀ h' : EuclideanSpace ℝ (Fin 2), a (∑ j : Fin 2, hvec j • φ j) h' = b_good h') := by
  intro φ hvec
  have hφ (i j : Fin 2) : ⟪φ i, φ j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp φ.orthonormal i j
  let a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ 2 * ⟪φ 0, u⟫_ℝ * ⟪φ 0, v⟫_ℝ + 3 * ⟪φ 1, u⟫_ℝ * ⟪φ 1, v⟫_ℝ)
      (fun u₁ u₂ v ↦ by simp only [inner_add_right]; ring)
      (fun c u v ↦ by simp only [real_inner_smul_right]; ring)
      (fun u v₁ v₂ ↦ by simp only [inner_add_right]; ring)
      (fun c u v ↦ by simp only [real_inner_smul_right]; ring)
  have hsym : ∀ u v, a u v = a v u := fun u v ↦ by
    simp only [a, LinearMap.mk₂_apply]; ring
  have hcoerc : ∀ u, u ≠ 0 → 0 < a u u := by
    intro u hu
    simp only [a, LinearMap.mk₂_apply]
    have hnonneg : 0 ≤ 2 * ⟪φ 0, u⟫_ℝ * ⟪φ 0, u⟫_ℝ + 3 * ⟪φ 1, u⟫_ℝ * ⟪φ 1, u⟫_ℝ := by
      nlinarith [sq_nonneg ⟪φ 0, u⟫_ℝ, sq_nonneg ⟪φ 1, u⟫_ℝ]
    refine hnonneg.lt_of_ne' fun hzero ↦ hu ?_
    have h0 : ⟪φ 0, u⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪φ 0, u⟫_ℝ, sq_nonneg ⟪φ 1, u⟫_ℝ]
    have h1 : ⟪φ 1, u⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪φ 0, u⟫_ℝ, sq_nonneg ⟪φ 1, u⟫_ℝ]
    rw [← φ.sum_repr' u, Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero]
  have hmat : galerkinStiffnessMatrix a φ = Matrix.diagonal ![2, 3] := by
    ext i j
    rw [galerkinStiffnessMatrix_symm_entry a hsym φ i j]
    fin_cases i <;> fin_cases j <;> simp [a, LinearMap.mk₂_apply, hφ]
  have hdet : IsUnit (galerkinStiffnessMatrix a φ).det := by
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨a, hsym, hcoerc, hmat, hdet, ?_, (galerkin_source_recovery a φ hdet hvec).1⟩
  dsimp only
  intro hweak_bad
  set A := galerkinStiffnessMatrix a φ
  set svec_bad := A⁻¹ *ᵥ hvec
  set b_bad := (innerSL ℝ (∑ j : Fin 2, svec_bad j • φ j)).toLinearMap
  have hmul : A *ᵥ hvec = A⁻¹ *ᵥ hvec :=
    ((galerkin_weak_iff_mulVec_eq a b_bad φ hvec).mp hweak_bad).trans
      (galerkinLoadVector_inner_eq φ svec_bad)
  have hsq : A *ᵥ (A *ᵥ hvec) = hvec := by
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have h0 := congrFun hsq 0
  rw [hmat] at h0
  simp only [hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
  norm_num at h0

private lemma memℓp_even_shifted_inv :
    Memℓp (fun n : ℕ ↦ if n % 2 = 0 then (((n / 2 : ℕ) : ℝ) + 2)⁻¹ else 0) 2 := by
  let c : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hc_pos (k : ℕ) : 0 < c k := by dsimp only [c]; positivity
  refine memℓp_gen ?_
  let tele : ℕ → ℝ := fun n ↦ 4 * ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))
  have htele_nonneg (n : ℕ) : 0 ≤ tele n := by
    dsimp only [tele]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hbase : Summable tele := by
    refine summable_of_sum_range_le htele_nonneg (c := 4) fun m ↦ ?_
    have hsum : ∑ n ∈ Finset.range m, tele n = 4 * (1 - 1 / ((m : ℝ) + 1)) := by
      induction m with
      | zero => simp [tele]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [tele]
        push_cast
        ring
    rw [hsum]
    have hpos : 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hbase
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  split_ifs with hpar
  · set k := n / 2
    have hnk : n = 2 * k := by omega
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle_den : ((n : ℝ) + 2) / 2 ≤ (k : ℝ) + 2 := by
      rw [hnk]; push_cast; linarith
    have hinv : c k ≤ 2 / ((n : ℝ) + 2) := by
      dsimp only [c]
      rw [← one_div_div ((n : ℝ) + 2) 2, one_div]
      exact inv_anti₀ (by positivity) hle_den
    have hsq : c k ^ 2 ≤ (2 / ((n : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ (hc_pos k).le hinv 2
    have hprod : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    have hfrac : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
      one_div_le_one_div_of_le (by positivity) hprod
    have hdiff :
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      field_simp; ring
    dsimp only [tele]
    calc
      c k ^ 2 ≤ (2 / ((n : ℝ) + 2)) ^ 2 := hsq
      _ = 4 * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp; ring
      _ ≤ 4 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by linarith
      _ = 4 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by rw [hdiff]
  · rw [zero_pow two_ne_zero]
    exact htele_nonneg n

private lemma lemma2_counterexample_subspace_props
    {c s : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hs_sq : ∀ k, s k ^ 2 = 1 - c k ^ 2)
    {X Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hmemY : ∀ z, z ∈ Y ↔ ∀ k : ℕ, z (2 * k + 1) = 0)
    (hmemX : ∀ z, z ∈ X ↔ ∀ k : ℕ, s k * z (2 * k) - c k * z (2 * k + 1) = 0) :
    ¬ FiniteDimensional ℝ X ∧ ¬ FiniteDimensional ℝ Y ∧ Y ⊓ Xᗮ = ⊥ := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_inner (n : ℕ) (z : lp (fun _ : ℕ ↦ ℝ) 2) : ⟪e n, z⟫_ℝ = z n := by
    rw [lp.inner_single_left]; simp
  have he_ij (i j : ℕ) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp orthonormal_lp_single i j
  have he_even_Y (k : ℕ) : e (2 * k) ∈ Y := (hmemY _).mpr fun j ↦ by
    rw [← he_inner, he_ij, ite_eq_right (by omega)]
  let g (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := c k • e (2 * k) + s k • e (2 * k + 1)
  have hg_X (k : ℕ) : g k ∈ X := (hmemX _).mpr fun j ↦ by
    rw [← he_inner, ← he_inner]
    dsimp only [g]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, he_ij, he_ij, he_ij, he_ij]
    rcases eq_or_ne j k with rfl | hne
    · have hne1 : ¬ (2 * j = 2 * j + 1) := by omega
      have hne2 : ¬ (2 * j + 1 = 2 * j) := by omega
      simp only [↓reduceIte, hne1, hne2]; ring
    · have h1 : ¬ (2 * j = 2 * k) := by omega
      have h2 : ¬ (2 * j = 2 * k + 1) := by omega
      have h3 : ¬ (2 * j + 1 = 2 * k) := by omega
      have h4 : ¬ (2 * j + 1 = 2 * k + 1) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]; ring
  have hY_inf : ¬ FiniteDimensional ℝ Y := by
    let yFam : ℕ → Y := fun k ↦ ⟨e (2 * k), he_even_Y k⟩
    have hy_orth : Orthonormal ℝ yFam := orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪e (2 * i), e (2 * j)⟫_ℝ = if i = j then 1 else 0
      rw [he_ij]
      by_cases hij : i = j
      · subst hij; simp
      · have h2 : 2 * i ≠ 2 * j := by omega
        simp [hij, h2]
    intro hfin
    have hlt : Module.rank ℝ Y < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ Y
    have hle := hy_orth.linearIndependent.cardinal_le_rank
    rw [Cardinal.mk_nat] at hle
    exact hlt.not_ge hle
  have hX_inf : ¬ FiniteDimensional ℝ X := by
    let xFam : ℕ → X := fun k ↦ ⟨g k, hg_X k⟩
    have hx_orth : Orthonormal ℝ xFam := orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪g i, g j⟫_ℝ = if i = j then 1 else 0
      dsimp only [g]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        he_ij, he_ij, he_ij, he_ij]
      rcases eq_or_ne i j with rfl | hne
      · simp only [↓reduceIte]
        have hne1 : ¬ (2 * i = 2 * i + 1) := by omega
        have hne2 : ¬ (2 * i + 1 = 2 * i) := by omega
        simp only [hne1, hne2, ↓reduceIte]
        nlinarith [hs_sq i]
      · have h1 : ¬ (2 * i = 2 * j) := by omega
        have h2 : ¬ (2 * i = 2 * j + 1) := by omega
        have h3 : ¬ (2 * i + 1 = 2 * j) := by omega
        have h4 : ¬ (2 * i + 1 = 2 * j + 1) := by omega
        simp only [hne, h1, h2, h3, h4, ↓reduceIte]; ring
    intro hfin
    have hlt : Module.rank ℝ X < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ X
    have hle := hx_orth.linearIndependent.cardinal_le_rank
    rw [Cardinal.mk_nat] at hle
    exact hlt.not_ge hle
  have hYXp_bot : Y ⊓ Xᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwY, hwXp⟩
    have hw_odd := (hmemY w).mp hwY
    have hw_even (k : ℕ) : w (2 * k) = 0 := by
      have h0 : ⟪g k, w⟫_ℝ = 0 := (Submodule.mem_orthogonal X w).mp hwXp (g k) (hg_X k)
      dsimp only [g] at h0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he_inner, he_inner,
        hw_odd k, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hc_pos k).ne'
    ext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact hw_even k
    · exact hw_odd k
  exact ⟨hX_inf, hY_inf, hYXp_bot⟩

/-- On the separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$, there
exist closed infinite-dimensional subspaces $X$ and $Y$ admitting orthogonal projections such that
$Y \cap X^\perp = \{0\}$, yet $Y$ strictly contains $P_Y(X) \oplus (Y \cap X^\perp)$. -/
theorem errata_lemma2_infiniteDim_counterexample :
    ∃ (X Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : X.HasOrthogonalProjection) (_ : Y.HasOrthogonalProjection),
      IsClosed (X : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsClosed (Y : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ¬ FiniteDimensional ℝ X ∧
      ¬ FiniteDimensional ℝ Y ∧
      Y ⊓ Xᗮ = ⊥ ∧
      Y ≠ (X.map Y.starProjection.toLinearMap) ⊔ (Y ⊓ Xᗮ) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_inner (n : ℕ) (z : lp (fun _ : ℕ ↦ ℝ) 2) : ⟪e n, z⟫_ℝ = z n := by
    rw [lp.inner_single_left]; simp
  have he_ij (i j : ℕ) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp orthonormal_lp_single i j
  let c : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let s : ℕ → ℝ := fun k ↦ Real.sqrt (1 - c k ^ 2)
  have hc_pos (k : ℕ) : 0 < c k := by dsimp only [c]; positivity
  have hc_le (k : ℕ) : c k ≤ 1 / 2 := by
    dsimp only [c]
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs_sq (k : ℕ) : s k ^ 2 = 1 - c k ^ 2 :=
    Real.sq_sqrt (by nlinarith [hc_pos k, hc_le k])
  let oddCLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (e (2 * k + 1))
  let pairCLM (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    s k • innerSL ℝ (e (2 * k)) - c k • innerSL ℝ (e (2 * k + 1))
  let Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := ⨅ k : ℕ, LinearMap.ker (oddCLM k).toLinearMap
  let X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := ⨅ k : ℕ, LinearMap.ker (pairCLM k).toLinearMap
  have hmemY (z : lp (fun _ : ℕ ↦ ℝ) 2) : z ∈ Y ↔ ∀ k : ℕ, z (2 * k + 1) = 0 := by
    simp [Y, Submodule.mem_iInf, oddCLM, he_inner]
  have hmemX (z : lp (fun _ : ℕ ↦ ℝ) 2) :
      z ∈ X ↔ ∀ k : ℕ, s k * z (2 * k) - c k * z (2 * k + 1) = 0 := by
    simp [X, Submodule.mem_iInf, pairCLM, he_inner]
  have hY_closed : IsClosed (Y : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun k ↦ isClosed_eq (oddCLM k).continuous continuous_const
  have hX_closed : IsClosed (X : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun k ↦ isClosed_eq (pairCLM k).continuous continuous_const
  have hY_comp : CompleteSpace Y := hY_closed.completeSpace_coe
  have hX_comp : CompleteSpace X := hX_closed.completeSpace_coe
  have hY_proj : Y.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Y
  have hX_proj : X.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace X
  have he_even_Y (k : ℕ) : e (2 * k) ∈ Y := (hmemY _).mpr fun j ↦ by
    rw [← he_inner, he_ij, ite_eq_right (by omega)]
  obtain ⟨hX_inf, hY_inf, hYXp_bot⟩ :=
    lemma2_counterexample_subspace_props hc_pos hs_sq hmemY hmemX
  let yStarFn : ℕ → ℝ := fun n ↦ if n % 2 = 0 then c (n / 2) else 0
  let yStar : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨yStarFn, memℓp_even_shifted_inv⟩
  have hyStar_Y : yStar ∈ Y := (hmemY yStar).mpr fun k ↦ by
    change yStarFn (2 * k + 1) = 0
    have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
    simp only [yStarFn, hodd, ↓reduceIte]
  refine ⟨X, Y, hX_proj, hY_proj, hX_closed, hY_closed, hX_inf, hY_inf, hYXp_bot, ?_⟩
  intro hEq
  rw [hYXp_bot, sup_bot_eq] at hEq
  have hyStar_map : yStar ∈ X.map Y.starProjection.toLinearMap := hEq ▸ hyStar_Y
  rcases hyStar_map with ⟨x, hxX, hproj_x⟩
  have hx_even (k : ℕ) : x (2 * k) = c k := by
    have h1 : (Y.starProjection x) (2 * k) = x (2 * k) := by
      rw [← he_inner, ← Submodule.inner_starProjection_left_eq_right Y,
        Submodule.starProjection_eq_self_iff.mpr (he_even_Y k), he_inner]
    have h2 : (Y.starProjection x) (2 * k) = yStar (2 * k) := by
      rw [← he_inner, ← he_inner]
      exact congrArg (⟪e (2 * k), ·⟫_ℝ) hproj_x
    have h3 : yStar (2 * k) = c k := by
      change yStarFn (2 * k) = c k
      have hev : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [yStarFn, hev, hdiv, ↓reduceIte]
    linarith
  have hx_odd (k : ℕ) : x (2 * k + 1) = s k := by
    have hrel := (hmemX x).mp hxX k
    rw [hx_even k, sub_eq_zero] at hrel
    exact mul_right_cancel₀ (hc_pos k).ne' (by linarith)
  have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable (by norm_num)
  have htend := hsum_x.tendsto_atTop_zero.comp
    (Filter.tendsto_atTop_mono (fun k : ℕ ↦ (by omega : k ≤ 2 * k + 1)) Filter.tendsto_id)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2 : ℝ) (by norm_num)
  have hlt := hN N le_rfl
  dsimp only [Function.comp_apply] at hlt
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hx_odd N, hs_sq N,
    Real.dist_eq, sub_zero, abs_of_nonneg (by nlinarith [hc_pos N, hc_le N])] at hlt
  nlinarith [hc_pos N, hc_le N]

end Papers.arxiv_1609_08821
