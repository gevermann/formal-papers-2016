module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cédric Herzet, Patrick Héas, Angélique Drémeau, "Model Reduction from Partial Observations",
arXiv:1609.08821 (v3), https://arxiv.org/abs/1609.08821. Original paper copyright (c) 2017 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1609_08821.Ellipsoid

/-!
# Practical Reduction Schemes, Biorthogonal Point-Estimate Manifolds, and Galerkin Surjectivity

This module formalizes Sections 4–5 and Appendix B of Cédric Herzet, Patrick Héas, and
Angélique Drémeau, *Model Reduction from Partial Observations* (`arXiv:1609.08821v3`):

1. **Greedy snapshot enrichment (Algorithm 1, Section 4)**: `greedyStep` enriches an approximation
   subspace $\hat{S}$ by a snapshot, reducing the distance at the chosen snapshot to zero,
   decreasing the worst-case approximation error monotonically, and increasing dimension by at most
   `1` per step (`greedyIter_finrank_le`).
2. **Ellipsoid and acceptance–rejection sampling validity (Algorithms 2 & 3, Section 4.3, and
   Section 4.5)**: any sample constructed via Step 6 of Algorithm 2 within the linear residual
   budget belongs to $\mathcal{M}_{\mathrm{prior}} \cap H_h$ (`algSampling1_sample_mem`), any
   sample passing the acceptance test of Algorithm 3 belongs to
   $\bigcap_{j=1}^L \{h' : \mathrm{dist}(h', V_j) \le \hat{\epsilon}_j\} \cap H_h$
   (`algSampling2_accept_mem`), and when $q = \dim W$, the posterior manifold splits as the
   Minkowski sum $\mathcal{M}_{\mathrm{post}} = \hat{\mathcal{M}} + \mathcal{E}_0$
   (Section 4.5, Equation (31), `posteriorManifold_eq_add_ellipsoidDeviation_zero`).
3. **Adversarial Setup 2 solution and point-estimate manifolds (Section 5, Equations (34)–(36) and
   Equation (39) at lines 1185–1187)**: for orthonormal families $\{\tilde{v}_j\}, \{\tilde{w}_j\}$
   satisfying $\langle \tilde{w}_i, \tilde{v}_j \rangle = 0$ ($i \neq j$) and
   $\langle \tilde{w}_j, \tilde{v}_j \rangle = \delta \in (0, 1)$ for $j < k$ and $1$ for
   $j \ge k$, the vectors $u_j = (1 - \delta^2)^{-1/2}(\tilde{v}_j - \delta \tilde{w}_j)$ form an
   orthonormal family orthogonal to all $\tilde{w}_i$ (`setup2_pointEstimate_annihilates_main`);
   for $k \le \min(n, m)$ and $\mathcal{M} = \mathcal{E}_{\mathrm{main}} +
   \mathcal{E}_{\mathrm{perturb}}$ (`setup2MainManifold`, `setup2PerturbManifold`), the Chebyshev
   point estimate annihilates $\mathcal{E}_{\mathrm{main}}$ and maps each perturbation vector to
   $\sum_{j < \min(n, m)} \beta_j \tilde{v}_j + \sum_{\min(n, m) \le j < m} \beta_j \tilde{w}_j$
   (`setup2_ellipsoidCenter_eq`), yielding the exact closed-form point-estimate manifold $\hat{M}$
   in Equation (39) (`setup2_pointEstimateManifold_eq`).
4. **Appendix B discrete Galerkin formulation and source-term surjectivity**: equivalence between
   the discrete weak variational problem $a(h, h') = b(h')$ ($\forall h' \in X_{\mathrm{fe}}$) and
   the matrix equation $A \mathbf{h} = \mathbf{b}$ in an orthonormal basis $\{\varphi_j\}$ of
   $X_{\mathrm{fe}}$ (`galerkin_weak_iff_mulVec_eq`), simplification $b_j = s_j$ when $c = 0$
   (`galerkinLoadVector_inner_eq`), and exact unique recovery of any target state
   $h \in X_{\mathrm{fe}}$ via the source coefficient choice $\mathbf{s} = A \mathbf{h}$
   (`galerkin_source_recovery`).

## Main declarations

* `Papers.arxiv_1609_08821.greedyStep`, `Papers.arxiv_1609_08821.greedyStep_def`,
  `Papers.arxiv_1609_08821.le_greedyStep`, `Papers.arxiv_1609_08821.mem_greedyStep_self`,
  `Papers.arxiv_1609_08821.infDist_greedyStep_self`,
  `Papers.arxiv_1609_08821.eworstApproxError_greedyStep_le`,
  `Papers.arxiv_1609_08821.greedyIter`, `Papers.arxiv_1609_08821.greedyIter_finrank_le`: Algorithm 1
  subspace enrichment properties.
* `Papers.arxiv_1609_08821.algSampling1Sample`, `Papers.arxiv_1609_08821.algSampling1Sample_def`,
  `Papers.arxiv_1609_08821.algSampling1_sample_mem`,
  `Papers.arxiv_1609_08821.algSampling2_accept_mem`,
  `Papers.arxiv_1609_08821.posteriorManifold_eq_add_ellipsoidDeviation_zero`: Algorithms 2 & 3 and
  the Section 4.5 Minkowski-sum identity.
* `Papers.arxiv_1609_08821.setup2MainVector`, `Papers.arxiv_1609_08821.setup2MainVector_def`,
  `Papers.arxiv_1609_08821.setup2_pointEstimate_annihilates_main`,
  `Papers.arxiv_1609_08821.setup2MainManifold`, `Papers.arxiv_1609_08821.setup2MainManifold_def`,
  `Papers.arxiv_1609_08821.setup2PerturbManifold`,
  `Papers.arxiv_1609_08821.setup2PerturbManifold_def`,
  `Papers.arxiv_1609_08821.setup2EllipsoidCenter`,
  `Papers.arxiv_1609_08821.setup2EllipsoidCenter_def`,
  `Papers.arxiv_1609_08821.setup2_ellipsoidCenter_eq`,
  `Papers.arxiv_1609_08821.setup2_pointEstimateManifold_eq`: Setup 2 (Section 5, Equations (34)–(36)
  and (39)) main/perturbation manifolds and closed-form point-estimate manifold.
* `Papers.arxiv_1609_08821.galerkinStiffnessMatrix`,
  `Papers.arxiv_1609_08821.galerkinStiffnessMatrix_def`,
  `Papers.arxiv_1609_08821.galerkinLoadVector`, `Papers.arxiv_1609_08821.galerkinLoadVector_def`,
  `Papers.arxiv_1609_08821.galerkinStiffnessMatrix_symm_entry`,
  `Papers.arxiv_1609_08821.galerkin_weak_iff_mulVec_eq`,
  `Papers.arxiv_1609_08821.galerkinLoadVector_inner_eq`,
  `Papers.arxiv_1609_08821.galerkin_source_recovery`: Appendix B discrete Galerkin equivalence and
  exact source-term surjectivity.

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Section 4 (Algorithms 1–4, Section 4.5 Equation (31)): `greedyStep`, `greedyIter`,
  `eworstApproxError_greedyStep_le`, `greedyIter_finrank_le`, `algSampling1Sample`,
  `algSampling1_sample_mem`, `algSampling2_accept_mem`,
  `posteriorManifold_eq_add_ellipsoidDeviation_zero`.
* Section 5 (Setup 2, Equations (34)–(36), lines 1029–1041, Equation (39) at lines 1185–1187):
  `setup2MainVector`, `setup2_pointEstimate_annihilates_main`, `setup2MainManifold`,
  `setup2PerturbManifold`, `setup2EllipsoidCenter`, `setup2_ellipsoidCenter_eq`,
  `setup2_pointEstimateManifold_eq`.
* Appendix B (Equations (84)–(86), lines 2045–2046): `galerkinStiffnessMatrix`,
  `galerkinLoadVector`, `galerkinStiffnessMatrix_symm_entry`, `galerkin_weak_iff_mulVec_eq`,
  `galerkinLoadVector_inner_eq`, `galerkin_source_recovery`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators Matrix ENNReal

namespace Papers.arxiv_1609_08821

/-! ### Greedy Subspace Enrichment and Fiber Sampling -/

section PracticalSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Enriches a submodule `S` by adjoining the span of a single vector `h`, returning
`S ⊔ ℝ ∙ h`. -/
@[expose]
def greedyStep (S : Submodule ℝ H) (h : H) : Submodule ℝ H :=
  S ⊔ Submodule.span ℝ {h}

/-- Definitional formula for `Papers.arxiv_1609_08821.greedyStep`. -/
theorem greedyStep_def (S : Submodule ℝ H) (h : H) :
    greedyStep S h = S ⊔ Submodule.span ℝ {h} := rfl

/-- The subspace `S` is contained in the enriched subspace `greedyStep S h`. -/
theorem le_greedyStep (S : Submodule ℝ H) (h : H) : S ≤ greedyStep S h :=
  le_sup_left

/-- Any adjoined snapshot `h` belongs to the enriched subspace `greedyStep S h`. -/
theorem mem_greedyStep_self (S : Submodule ℝ H) (h : H) : h ∈ greedyStep S h :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton h))

/-- The metric distance from `h` to the enriched subspace `greedyStep S h` vanishes. -/
@[simp]
theorem infDist_greedyStep_self (S : Submodule ℝ H) (h : H) :
    Metric.infDist h (greedyStep S h : Set H) = 0 :=
  Metric.infDist_zero_of_mem (mem_greedyStep_self S h)

/-- Enriching `S` to `greedyStep S h` monotonically decreases the worst-case approximation error
on every set `M`. -/
theorem eworstApproxError_greedyStep_le (M : Set H) (S : Submodule ℝ H) (h : H) :
    eworstApproxError M (greedyStep S h) ≤ eworstApproxError M S :=
  eworstApproxError_anti_subspace (le_greedyStep S h)

/-- Iterated greedy subspace generated from the zero subspace `⊥` and a sequence of selected
snapshots `snap : ℕ → H`. -/
@[expose]
def greedyIter (snap : ℕ → H) : ℕ → Submodule ℝ H
  | 0 => ⊥
  | k + 1 => greedyStep (greedyIter snap k) (snap k)

/-- After `k` greedy enrichment steps, `greedyIter snap k` is finite-dimensional of dimension at
most `k`, and every selected snapshot `snap j` (`j < k`) belongs to `greedyIter snap k`. -/
theorem greedyIter_finrank_le (snap : ℕ → H) (k : ℕ) :
    FiniteDimensional ℝ (greedyIter snap k) ∧
      Module.finrank ℝ (greedyIter snap k) ≤ k ∧
      ∀ j < k, snap j ∈ greedyIter snap k := by
  induction k with
  | zero =>
    have hfin0 : FiniteDimensional ℝ (greedyIter snap 0) := by
      change FiniteDimensional ℝ (⊥ : Submodule ℝ H)
      infer_instance
    refine ⟨hfin0, ?_, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    change Module.finrank ℝ (⊥ : Submodule ℝ H) ≤ 0
    rw [finrank_bot]
  | succ k ih =>
    rcases ih with ⟨hfin, hdim, hmem⟩
    have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ {snap k}) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
    have hfin' : FiniteDimensional ℝ (greedyIter snap (k + 1)) := by
      change FiniteDimensional ℝ ↥(greedyIter snap k ⊔ Submodule.span ℝ {snap k})
      infer_instance
    refine ⟨hfin', ?_, ?_⟩
    · have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (greedyIter snap k) (Submodule.span ℝ {snap k})
      have hspan : Module.finrank ℝ (Submodule.span ℝ {snap k}) ≤ 1 := by
        by_cases h0 : snap k = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h0]
      change Module.finrank ℝ ↥(greedyIter snap k ⊔ Submodule.span ℝ {snap k}) ≤ k + 1
      omega
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact le_greedyStep _ _ (hmem j hlt)
      · exact mem_greedyStep_self _ _

/-- Any candidate `x` in the observation fiber `obsFiber W h` satisfying the orthogonal-projection
norm bounds `∀ j, ‖(V_fam j)ᗮ.starProjection x‖ ≤ ε_fam j` belongs to
`degenerateEllipsoidIntersection V_fam ε_fam ∩ obsFiber W h`. -/
theorem algSampling2_accept_mem {ι : Type*} (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (V_fam : ι → Submodule ℝ H) [∀ j, (V_fam j).HasOrthogonalProjection] (ε_fam : ι → ℝ)
    {h x : H} (hxH : x ∈ obsFiber W h)
    (haccept : ∀ j, ‖(V_fam j)ᗮ.starProjection x‖ ≤ ε_fam j) :
    x ∈ degenerateEllipsoidIntersection V_fam ε_fam ∩ obsFiber W h := by
  refine ⟨?_, hxH⟩
  rw [mem_degenerateEllipsoidIntersection_iff]
  intro j
  rw [← (V_fam j).dist_starProjection_eq_infDist x, dist_eq_norm,
    ← (V_fam j).starProjection_orthogonal_val]
  exact haccept j

section AlgSampling1Def

variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Fiber-ellipsoid sample vector constructed from the Chebyshev center `ellipsoidCenter V W h`,
principal-axis coefficients `b`, degenerate-direction coefficients `d`, and residual vector `z`:
$$h_{\mathrm{sample}} = h_{\mathrm{center}}(h) - \sum_{j=p}^{q-1} b_j \lambda_j^{-1} \phi_j
  + \sum_{j=q}^{n-1} d_j v_j^* + z.$$ -/
@[expose]
def algSampling1Sample (h : H) (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) : H :=
  ellipsoidCenter V W h +
    (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
     (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        d j • ((suitableRightBasis V W j : V) : H)) + z)

/-- Definitional formula for `Papers.arxiv_1609_08821.algSampling1Sample`. -/
theorem algSampling1Sample_def (h : H) (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) :
    algSampling1Sample V W h b d z =
      ellipsoidCenter V W h +
        (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
         (∑ j ∈ Finset.univ.filter
            (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
            d j • ((suitableRightBasis V W j : V) : H)) + z) := rfl

end AlgSampling1Def

variable [CompleteSpace H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- In a complete real inner product space `H`, for `0 ≤ εhat`, `z ∈ Wᗮ ⊓ Vᗮ`, and parameters
`γ ≤ ellipsoidRadiusSq V W εhat h` and `π` with $\sum_{j=p}^{q-1} b_j^2 = \gamma \pi$ and
$\|z\|^2 = \gamma(1 - \pi)$, the vector `algSampling1Sample V W h b d z` belongs to
`degenerateEllipsoid V εhat ∩ obsFiber W h`. -/
theorem algSampling1_sample_mem {εhat : ℝ} (hεhat : 0 ≤ εhat) (h : H)
    (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) (hz : z ∈ Wᗮ ⊓ Vᗮ)
    {π γ : ℝ} (hγ_le : γ ≤ ellipsoidRadiusSq V W εhat h)
    (hb_sq : ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2 = γ * π)
    (hz_sq : ‖z‖ ^ 2 = γ * (1 - π)) :
    algSampling1Sample V W h b d z ∈ degenerateEllipsoid V εhat ∩ obsFiber W h := by
  refine (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h _).mpr
    ⟨_, ⟨b, d, z, hz, ?_, rfl⟩, rfl⟩
  linarith

/-- In a complete real inner product space `H` with `0 ≤ εhat`, when
`posSVCount V W = Module.finrank ℝ W` so that no observation directions lie in `W ⊓ Vᗮ`, the
residual budget `ellipsoidRadiusSq V W εhat h` is independent of `h` and the posterior manifold
splits as the Minkowski sum
$$\mathcal{M}_{\mathrm{post}} = \{h_{\mathrm{center}}(h) + y : h \in \mathcal{M},\;
  y \in \mathcal{E}_0\}.$$ -/
theorem posteriorManifold_eq_add_ellipsoidDeviation_zero
    {M : Set H} {εhat : ℝ} (hεhat : 0 ≤ εhat)
    (hqW : posSVCount V W = Module.finrank ℝ W) :
    posteriorManifold W (degenerateEllipsoid V εhat) M =
      {x : H | ∃ h ∈ M, ∃ y ∈ ellipsoidDeviation V W εhat 0,
        x = ellipsoidCenter V W h + y} := by
  have hrad_const (h : H) : ellipsoidRadiusSq V W εhat h = ellipsoidRadiusSq V W εhat 0 := by
    rw [ellipsoidRadiusSq_def, ellipsoidRadiusSq_zero]
    have hemp : Finset.univ.filter
        (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact hqW.symm ▸ j.2
    rw [hemp, Finset.sum_empty, sub_zero]
  have hdev_eq (h : H) : ellipsoidDeviation V W εhat h = ellipsoidDeviation V W εhat 0 := by
    ext y
    simp only [ellipsoidDeviation_def, hrad_const h]
  ext x
  rw [posteriorManifold_eq_biUnion_inter, Set.mem_iUnion₂]
  constructor
  · rintro ⟨h, hh, hx⟩
    obtain ⟨y, hy, rfl⟩ := (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h x).mp hx
    rw [hdev_eq h] at hy
    exact ⟨h, hh, y, hy, rfl⟩
  · rintro ⟨h, hh, y, hy, rfl⟩
    rw [← hdev_eq h] at hy
    exact ⟨h, hh, (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h _).mpr ⟨y, hy, rfl⟩⟩

end PracticalSchemes

/-! ### Biorthogonal Point-Estimate Manifolds -/

section Setup2PointEstimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized vector $u = (1 - \delta^2)^{-1/2} (\tilde{v} - \delta \tilde{w})$ removing the
component of `vtilde` along `wtilde` at correlation `δ`. -/
@[expose]
def setup2MainVector (vtilde wtilde : H) (δ : ℝ) : H :=
  (Real.sqrt (1 - δ ^ 2))⁻¹ • (vtilde - δ • wtilde)

/-- Definitional formula for `Papers.arxiv_1609_08821.setup2MainVector`. -/
theorem setup2MainVector_def (vtilde wtilde : H) (δ : ℝ) :
    setup2MainVector vtilde wtilde δ =
      (Real.sqrt (1 - δ ^ 2))⁻¹ • (vtilde - δ • wtilde) := rfl

/-- Given orthonormal families `vtilde` and `wtilde` with $\langle \tilde{w}_i, \tilde{v}_j
\rangle = 0$ for $i \neq j$ and $\langle \tilde{w}_j, \tilde{v}_j \rangle = \delta \in (0, 1)$
for $j < k \le N_{\max}$, the vectors `setup2MainVector (vtilde j) (wtilde j) δ` ($j < k$) form
an orthonormal family orthogonal to every `wtilde i` ($i < N_{\max}$). -/
theorem setup2_pointEstimate_annihilates_main {Nmax : ℕ}
    (vtilde wtilde : Fin Nmax → H) (hv : Orthonormal ℝ vtilde) (hw : Orthonormal ℝ wtilde)
    {k : ℕ} (hk : k ≤ Nmax) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbi_off : ∀ i j : Fin Nmax, i ≠ j → ⟪wtilde i, vtilde j⟫_ℝ = 0)
    (hbi_diag : ∀ j : Fin Nmax, (j : ℕ) < k → ⟪wtilde j, vtilde j⟫_ℝ = δ) :
    let u : Fin k → H := fun j ↦
      setup2MainVector (vtilde ⟨j, j.2.trans_le hk⟩) (wtilde ⟨j, j.2.trans_le hk⟩) δ
    Orthonormal ℝ u ∧ ∀ (j : Fin k) (i : Fin Nmax), ⟪wtilde i, u j⟫_ℝ = 0 := by
  intro u
  have h1δ : 0 < 1 - δ ^ 2 := by nlinarith
  have horth_w : ∀ (j : Fin k) (i : Fin Nmax), ⟪wtilde i, u j⟫_ℝ = 0 := by
    intro j i
    dsimp only [u, setup2MainVector]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    set jN : Fin Nmax := ⟨j, j.2.trans_le hk⟩
    rcases eq_or_ne i jN with rfl | hne
    · have h1 : ⟪wtilde jN, wtilde jN⟫_ℝ = 1 :=
        (orthonormal_iff_ite.mp hw jN jN).trans (ite_eq_left rfl)
      rw [hbi_diag jN j.2, h1]; ring
    · have h0 : ⟪wtilde i, wtilde jN⟫_ℝ = 0 :=
        (orthonormal_iff_ite.mp hw i jN).trans (ite_eq_right hne)
      rw [hbi_off i jN hne, h0]; ring
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, horth_w⟩
  dsimp only [u, setup2MainVector]
  set iN : Fin Nmax := ⟨i, i.2.trans_le hk⟩
  set jN : Fin Nmax := ⟨j, j.2.trans_le hk⟩
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_ne i j with rfl | hne
  · simp only [↓reduceIte]
    have hvv : ⟪vtilde iN, vtilde iN⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hv iN iN).trans (ite_eq_left rfl)
    have hww : ⟪wtilde iN, wtilde iN⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hw iN iN).trans (ite_eq_left rfl)
    have hwv : ⟪wtilde iN, vtilde iN⟫_ℝ = δ := hbi_diag iN i.2
    have hvw : ⟪vtilde iN, wtilde iN⟫_ℝ = δ := by rw [real_inner_comm, hwv]
    rw [hvv, hww, hwv, hvw]
    have hsq : Real.sqrt (1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1δ.le
    calc
      (Real.sqrt (1 - δ ^ 2))⁻¹ * ((Real.sqrt (1 - δ ^ 2))⁻¹ *
          (1 - δ * δ - (δ * δ - δ * (δ * 1))))
          = (1 - δ ^ 2) / Real.sqrt (1 - δ ^ 2) ^ 2 := by ring
      _ = (1 - δ ^ 2) / (1 - δ ^ 2) := by rw [hsq]
      _ = 1 := div_self h1δ.ne'
  · simp only [hne, ↓reduceIte]
    have hneN : iN ≠ jN := by
      intro h
      exact hne (Fin.ext (by simpa [iN, jN] using congrArg Fin.val h))
    have hvv : ⟪vtilde iN, vtilde jN⟫_ℝ = 0 :=
      (orthonormal_iff_ite.mp hv iN jN).trans (ite_eq_right hneN)
    have hww : ⟪wtilde iN, wtilde jN⟫_ℝ = 0 :=
      (orthonormal_iff_ite.mp hw iN jN).trans (ite_eq_right hneN)
    have hwv : ⟪wtilde iN, vtilde jN⟫_ℝ = 0 := hbi_off iN jN hneN
    have hvw : ⟪vtilde iN, wtilde jN⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hbi_off jN iN hneN.symm
    rw [hvv, hww, hwv, hvw]; ring

/-- Ellipsoid of main variations spanned by the vectors `setup2MainVector` of a pair
`(vtilde, wtilde)` at correlation `δ` and radius `εmain`:
$$\mathcal{E}_{\mathrm{main}} = \left\{ \sum_{j=0}^{k-1} \alpha_j u_j :
  \sum_{j=0}^{k-1} \alpha_j^2 \le \epsilon_{\mathrm{main}}^2 \right\}.$$ -/
@[expose]
def setup2MainManifold {Nmax : ℕ} (vtilde wtilde : Fin Nmax → H) (k : ℕ) (hk : k ≤ Nmax)
    (δ εmain : ℝ) : Set H :=
  {x : H | ∃ α : Fin k → ℝ, (∑ j : Fin k, α j ^ 2) ≤ εmain ^ 2 ∧
    x = ∑ j : Fin k,
      α j • setup2MainVector (vtilde ⟨j, j.2.trans_le hk⟩) (wtilde ⟨j, j.2.trans_le hk⟩) δ}

/-- Definitional formula for `Papers.arxiv_1609_08821.setup2MainManifold`. -/
theorem setup2MainManifold_def {Nmax : ℕ} (vtilde wtilde : Fin Nmax → H) (k : ℕ) (hk : k ≤ Nmax)
    (δ εmain : ℝ) :
    setup2MainManifold vtilde wtilde k hk δ εmain =
      {x : H | ∃ α : Fin k → ℝ, (∑ j : Fin k, α j ^ 2) ≤ εmain ^ 2 ∧
        x = ∑ j : Fin k,
          α j • setup2MainVector (vtilde ⟨j, j.2.trans_le hk⟩)
            (wtilde ⟨j, j.2.trans_le hk⟩) δ} := rfl

/-- Weighted perturbation ellipsoid along a family `wtilde`, scaling the first `k` coordinates by
`δ` subject to $\sum_{j=0}^{N_{\max}-1} \gamma_j^2 \beta_j^2 \le \epsilon_{\mathrm{perturb}}^2$:
$$\mathcal{E}_{\mathrm{perturb}} = \left\{ \delta \sum_{j < k} \beta_j \tilde{w}_j +
  \sum_{j \ge k} \beta_j \tilde{w}_j :
  \sum_{j=0}^{N_{\max}-1} \gamma_j^2 \beta_j^2 \le \epsilon_{\mathrm{perturb}}^2 \right\}.$$ -/
@[expose]
def setup2PerturbManifold {Nmax : ℕ} (wtilde : Fin Nmax → H) (k : ℕ) (δ εperturb : ℝ)
    (γ : Fin Nmax → ℝ) : Set H :=
  {x : H | ∃ β : Fin Nmax → ℝ, (∑ j : Fin Nmax, (γ j) ^ 2 * (β j) ^ 2) ≤ εperturb ^ 2 ∧
    x = ∑ j : Fin Nmax, ((if (j : ℕ) < k then δ else 1) * β j) • wtilde j}

/-- Definitional formula for `Papers.arxiv_1609_08821.setup2PerturbManifold`. -/
theorem setup2PerturbManifold_def {Nmax : ℕ} (wtilde : Fin Nmax → H) (k : ℕ) (δ εperturb : ℝ)
    (γ : Fin Nmax → ℝ) :
    setup2PerturbManifold wtilde k δ εperturb γ =
      {x : H | ∃ β : Fin Nmax → ℝ, (∑ j : Fin Nmax, (γ j) ^ 2 * (β j) ^ 2) ≤ εperturb ^ 2 ∧
        x = ∑ j : Fin Nmax, ((if (j : ℕ) < k then δ else 1) * β j) • wtilde j} := rfl

/-- Closed-form point-estimate vector associated to coefficient vector `β` for prior dimension `n`
and observation dimension `m`:
$$\hat{h}(\beta) = \sum_{j=0}^{\min(n, m)-1} \beta_j \tilde{v}_j +
  \sum_{j=\min(n, m)}^{m-1} \beta_j \tilde{w}_j.$$ -/
@[expose]
def setup2EllipsoidCenter {Nmax : ℕ} (vtilde wtilde : Fin Nmax → H) (n m : ℕ)
    (hn : n ≤ Nmax) (hm : m ≤ Nmax) (β : Fin Nmax → ℝ) : H :=
  ∑ j : Fin m, β ⟨j, j.2.trans_le hm⟩ •
    (if hj : (j : ℕ) < min n m then
      vtilde ⟨j, (lt_min_iff.mp hj).1.trans_le hn⟩
    else
      wtilde ⟨j, j.2.trans_le hm⟩)

/-- Definitional formula for `Papers.arxiv_1609_08821.setup2EllipsoidCenter`. -/
theorem setup2EllipsoidCenter_def {Nmax : ℕ} (vtilde wtilde : Fin Nmax → H) (n m : ℕ)
    (hn : n ≤ Nmax) (hm : m ≤ Nmax) (β : Fin Nmax → ℝ) :
    setup2EllipsoidCenter vtilde wtilde n m hn hm β =
      ∑ j : Fin m, β ⟨j, j.2.trans_le hm⟩ •
        (if (j : ℕ) < min n m then vtilde ⟨j, j.2.trans_le hm⟩
         else wtilde ⟨j, j.2.trans_le hm⟩) :=
  Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- For orthonormal families `vtilde` and `wtilde` satisfying $\langle \tilde{w}_i, \tilde{v}_j
\rangle = 0$ ($i \neq j$) and $\langle \tilde{w}_j, \tilde{v}_j \rangle = \delta \in (0, 1)$ for
$j < k$ and $1$ for $j \ge k$, with $k \le \min(n, m)$, $V = \mathrm{span}\{\tilde{v}_j : j < n\}$,
and $W = \mathrm{span}\{\tilde{w}_j : j < m\}$, the Chebyshev point estimate
`ellipsoidCenter V W (hmain + hpert)` of any sum of `hmain ∈ setup2MainManifold` and a perturbation
vector $h_{\mathrm{pert}} = \sum_{j=0}^{N_{\max}-1} (\text{if } j < k \text{ then } \delta
\text{ else } 1) \beta_j \tilde{w}_j$ equals `setup2EllipsoidCenter vtilde wtilde n m hn hm β`,
independent of `hmain` and `δ`. -/
theorem setup2_ellipsoidCenter_eq {Nmax : ℕ}
    (vtilde wtilde : Fin Nmax → H) (hv : Orthonormal ℝ vtilde) (hw : Orthonormal ℝ wtilde)
    {k n m : ℕ} (hk : k ≤ min n m) (hn : n ≤ Nmax) (hm : m ≤ Nmax)
    {V W : Submodule ℝ H} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hV : V = Submodule.span ℝ (Set.range fun j : Fin n ↦ vtilde ⟨j, j.2.trans_le hn⟩))
    (hW : W = Submodule.span ℝ (Set.range fun j : Fin m ↦ wtilde ⟨j, j.2.trans_le hm⟩))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbi_off : ∀ i j : Fin Nmax, i ≠ j → ⟪wtilde i, vtilde j⟫_ℝ = 0)
    (hbi_diag : ∀ j : Fin Nmax, ⟪wtilde j, vtilde j⟫_ℝ = if (j : ℕ) < k then δ else 1)
    {εmain : ℝ} {hmain : H}
    (hhmain : hmain ∈
      setup2MainManifold vtilde wtilde k (hk.trans ((min_le_left n m).trans hn)) δ εmain)
    (β : Fin Nmax → ℝ) :
    let hpert : H := ∑ j : Fin Nmax, ((if (j : ℕ) < k then δ else 1) * β j) • wtilde j
    ellipsoidCenter V W (hmain + hpert) = setup2EllipsoidCenter vtilde wtilde n m hn hm β := by
  intro hpert
  have hkN : k ≤ Nmax := hk.trans ((min_le_left n m).trans hn)
  set c := setup2EllipsoidCenter vtilde wtilde n m hn hm β
  refine (ellipsoidCenter_unique V W (hmain + hpert) c ?_ ?_).symm
  · rw [show c = _ from setup2EllipsoidCenter_def vtilde wtilde n m hn hm β]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    set jN : Fin Nmax := ⟨j, j.2.trans_le hm⟩
    have hw_mem : wtilde jN ∈ W := hW ▸ Submodule.subset_span ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < min n m
    · rw [ite_eq_left hj]
      set s : ℝ := if (j : ℕ) < k then δ else 1
      have hs_pos : 0 < s := by dsimp only [s]; split_ifs <;> linarith
      have hv_mem : vtilde jN ∈ V :=
        hV ▸ Submodule.subset_span ⟨⟨j, (lt_min_iff.mp hj).1⟩, rfl⟩
      have hdiff_orth : wtilde jN - s • vtilde jN ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [hV] at hu
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
        rintro _ ⟨l, rfl⟩
        set lN : Fin Nmax := ⟨l, l.2.trans_le hn⟩
        change ⟪vtilde lN, wtilde jN - s • vtilde jN⟫_ℝ = 0
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm (wtilde jN) (vtilde lN)]
        rcases eq_or_ne lN jN with heq | hne
        · rw [heq]
          have hvv : ⟪vtilde jN, vtilde jN⟫_ℝ = 1 :=
            (orthonormal_iff_ite.mp hv jN jN).trans (ite_eq_left rfl)
          rw [hbi_diag jN, hvv]
          dsimp only [s, jN]
          ring
        · have hvv : ⟪vtilde lN, vtilde jN⟫_ℝ = 0 :=
            (orthonormal_iff_ite.mp hv lN jN).trans (ite_eq_right hne)
          rw [hbi_off jN lN hne.symm, hvv]
          ring
      have hproj : V.starProjection (wtilde jN) = s • vtilde jN := by
        have h0 : V.starProjection (wtilde jN - s • vtilde jN) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff V).mpr hdiff_orth
        rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (V.smul_mem s hv_mem),
          sub_eq_zero] at h0
        exact h0
      refine Submodule.mem_sup_left ⟨s⁻¹ • wtilde jN, W.smul_mem s⁻¹ hw_mem, ?_⟩
      change V.starProjection (s⁻¹ • wtilde jN) = vtilde jN
      rw [map_smul, hproj, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    · rw [ite_eq_right hj]
      refine Submodule.mem_sup_right ⟨hw_mem, ?_⟩
      change wtilde jN ∈ Vᗮ
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [hV] at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨l, rfl⟩
      have hne : (⟨l, l.2.trans_le hn⟩ : Fin Nmax) ≠ jN := by
        intro heq
        have hval : (l : ℕ) = j := congrArg Fin.val heq
        have := l.2
        have := j.2
        omega
      rw [real_inner_comm]
      exact hbi_off jN _ hne.symm
  · have hdiff_orth : c - (hmain + hpert) ∈ Wᗮ := by
      have hu_orth := (setup2_pointEstimate_annihilates_main vtilde wtilde hv hw hkN hδ0 hδ1
        hbi_off (fun j hj ↦ by rw [hbi_diag j, ite_eq_left hj])).2
      rw [Submodule.mem_orthogonal]
      intro w hw_in
      rw [hW] at hw_in
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw_in
      rintro _ ⟨i, rfl⟩
      set iN : Fin Nmax := ⟨i, i.2.trans_le hm⟩
      have hhmain_orth : ⟪wtilde iN, hmain⟫_ℝ = 0 := by
        rcases hhmain with ⟨α, -, rfl⟩
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_smul_right, hu_orth j iN, mul_zero]
      have hhpert_eq : ⟪wtilde iN, hpert⟫_ℝ = (if (i : ℕ) < k then δ else 1) * β iN := by
        dsimp only [hpert]
        rw [inner_sum, Finset.sum_eq_single iN]
        · have h1 : ⟪wtilde iN, wtilde iN⟫_ℝ = 1 :=
            (orthonormal_iff_ite.mp hw iN iN).trans (ite_eq_left rfl)
          rw [real_inner_smul_right, h1, mul_one]
        · intro j _ hne
          have h0 : ⟪wtilde iN, wtilde j⟫_ℝ = 0 :=
            (orthonormal_iff_ite.mp hw iN j).trans (ite_eq_right (Ne.symm hne))
          rw [real_inner_smul_right, h0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ iN) hnot
      have hc_eq : ⟪wtilde iN, c⟫_ℝ = (if (i : ℕ) < k then δ else 1) * β iN := by
        rw [show c = _ from setup2EllipsoidCenter_def vtilde wtilde n m hn hm β,
          inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_right]
          by_cases hi : (i : ℕ) < min n m
          · rw [ite_eq_left hi, hbi_diag iN, mul_comm]
          · have h1 : ⟪wtilde iN, wtilde iN⟫_ℝ = 1 :=
              (orthonormal_iff_ite.mp hw iN iN).trans (ite_eq_left rfl)
            have hik : ¬ (i : ℕ) < k := by omega
            rw [ite_eq_right hi, ite_eq_right hik, h1, mul_one, one_mul]
        · intro j _ hne
          set jN : Fin Nmax := ⟨j, j.2.trans_le hm⟩
          have hneN : iN ≠ jN := fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm)
          rw [real_inner_smul_right]
          by_cases hj : (j : ℕ) < min n m
          · rw [ite_eq_left hj, hbi_off iN jN hneN, mul_zero]
          · have h0 : ⟪wtilde iN, wtilde jN⟫_ℝ = 0 :=
              (orthonormal_iff_ite.mp hw iN jN).trans (ite_eq_right hneN)
            rw [ite_eq_right hj, h0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [inner_sub_right, inner_add_right, hhmain_orth, hhpert_eq, hc_eq]
      ring
    have h0 : W.starProjection (c - (hmain + hpert)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W).mpr hdiff_orth
    rwa [map_sub, sub_eq_zero] at h0

/-- Under the biorthogonal correlation conditions $\langle \tilde{w}_i, \tilde{v}_j \rangle = 0$
($i \neq j$) and $\langle \tilde{w}_j, \tilde{v}_j \rangle = \delta \in (0, 1)$ for $j < k$ and $1$
for $j \ge k$, with $k \le \min(n, m)$, $V = \mathrm{span}\{\tilde{v}_j : j < n\}$, and
$W = \mathrm{span}\{\tilde{w}_j : j < m\}$, the Chebyshev point-estimate manifold of the Minkowski
sum $\mathcal{E}_{\mathrm{main}} + \mathcal{E}_{\mathrm{perturb}}$ equals
$$\hat{\mathcal{M}} = \left\{ \sum_{j=0}^{\min(n, m)-1} \beta_j \tilde{v}_j +
  \sum_{j=\min(n, m)}^{m-1} \beta_j \tilde{w}_j :
  \sum_{j=0}^{m-1} \gamma_j^2 \beta_j^2 \le \epsilon_{\mathrm{perturb}}^2 \right\}.$$ -/
theorem setup2_pointEstimateManifold_eq {Nmax : ℕ}
    (vtilde wtilde : Fin Nmax → H) (hv : Orthonormal ℝ vtilde) (hw : Orthonormal ℝ wtilde)
    {k n m : ℕ} (hk : k ≤ min n m) (hn : n ≤ Nmax) (hm : m ≤ Nmax)
    {V W : Submodule ℝ H} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hV : V = Submodule.span ℝ (Set.range fun j : Fin n ↦ vtilde ⟨j, j.2.trans_le hn⟩))
    (hW : W = Submodule.span ℝ (Set.range fun j : Fin m ↦ wtilde ⟨j, j.2.trans_le hm⟩))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbi_off : ∀ i j : Fin Nmax, i ≠ j → ⟪wtilde i, vtilde j⟫_ℝ = 0)
    (hbi_diag : ∀ j : Fin Nmax, ⟪wtilde j, vtilde j⟫_ℝ = if (j : ℕ) < k then δ else 1)
    (εmain εperturb : ℝ) (γ : Fin Nmax → ℝ) :
    let hkN : k ≤ Nmax := hk.trans ((min_le_left n m).trans hn)
    (ellipsoidCenter V W) ''
      {h : H | ∃ hm' ∈ setup2MainManifold vtilde wtilde k hkN δ εmain,
        ∃ hp' ∈ setup2PerturbManifold wtilde k δ εperturb γ, h = hm' + hp'} =
      {c : H | ∃ β : Fin m → ℝ,
        (∑ j : Fin m, (γ ⟨j, j.2.trans_le hm⟩) ^ 2 * (β j) ^ 2) ≤ εperturb ^ 2 ∧
        c = ∑ j : Fin m, β j •
          (if (j : ℕ) < min n m then vtilde ⟨j, j.2.trans_le hm⟩
           else wtilde ⟨j, j.2.trans_le hm⟩)} := by
  intro hkN
  ext c
  constructor
  · rintro ⟨_, ⟨hm', hhm', _, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩
    rw [setup2_ellipsoidCenter_eq vtilde wtilde hv hw hk hn hm hV hW hδ0 hδ1 hbi_off hbi_diag
      hhm' β, setup2EllipsoidCenter_def]
    refine ⟨fun j ↦ β ⟨j, j.2.trans_le hm⟩, ?_, rfl⟩
    let emb : Fin m ↪ Fin Nmax :=
      ⟨fun j ↦ ⟨j, j.2.trans_le hm⟩, fun _ _ heq ↦ Fin.ext (Fin.mk.inj heq)⟩
    have hmap :
        (∑ j : Fin m, (γ ⟨j, j.2.trans_le hm⟩) ^ 2 * (β ⟨j, j.2.trans_le hm⟩) ^ 2) =
          ∑ j ∈ Finset.univ.map emb, (γ j) ^ 2 * (β j) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hβ
  · rintro ⟨β₀, hβ₀, rfl⟩
    let β : Fin Nmax → ℝ := fun j ↦ if hj : (j : ℕ) < m then β₀ ⟨j, hj⟩ else 0
    have h0_main : (0 : H) ∈ setup2MainManifold vtilde wtilde k hkN δ εmain := by
      refine ⟨0, ?_, by simp⟩
      simpa using sq_nonneg εmain
    let hp' : H := ∑ j : Fin Nmax, ((if (j : ℕ) < k then δ else 1) * β j) • wtilde j
    have hhp' : hp' ∈ setup2PerturbManifold wtilde k δ εperturb γ := by
      refine ⟨β, ?_, rfl⟩
      have hsum_eq :
          (∑ j : Fin Nmax, (γ j) ^ 2 * (β j) ^ 2) =
            ∑ j : Fin m, (γ ⟨j, j.2.trans_le hm⟩) ^ 2 * (β₀ j) ^ 2 := by
        have hflt :
            (∑ j : Fin Nmax, (γ j) ^ 2 * (β j) ^ 2) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin Nmax ↦ (j : ℕ) < m),
                (γ j) ^ 2 * (β j) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : (j : ℕ) < m
          · rw [ite_eq_left hj]
          · simp [β, hj]
        rw [hflt]
        refine Finset.sum_bij (fun (j : Fin Nmax) (hj : j ∈ Finset.univ.filter _) ↦
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 _ j2 _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro j _
          exact ⟨⟨j, j.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
            Fin.ext rfl⟩
        · intro j hj
          have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
          simp [β, hjm]
      exact hsum_eq.trans_le hβ₀
    refine ⟨0 + hp', ⟨0, h0_main, hp', hhp', rfl⟩, ?_⟩
    rw [setup2_ellipsoidCenter_eq vtilde wtilde hv hw hk hn hm hV hW hδ0 hδ1 hbi_off hbi_diag
      h0_main β, setup2EllipsoidCenter_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [β, j.2]

end Setup2PointEstimate

/-! ### Discrete Galerkin Weak Formulation and Source Recovery -/

section GalerkinAppendix

variable {Xfe : Type*} [NormedAddCommGroup Xfe] [InnerProductSpace ℝ Xfe]

/-- Stiffness matrix $A_{i,j} = a(\varphi_j, \varphi_i)$ of a bilinear form
$a : X_{\mathrm{fe}} \toₗ[ℝ] X_{\mathrm{fe}} \toₗ[ℝ] \mathbb{R}$ in an orthonormal basis `φ`. -/
@[expose]
def galerkinStiffnessMatrix {Nfe : ℕ} (a : Xfe →ₗ[ℝ] Xfe →ₗ[ℝ] ℝ)
    (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) : Matrix (Fin Nfe) (Fin Nfe) ℝ :=
  Matrix.of fun i j ↦ a (φ j) (φ i)

/-- Definitional formula for `Papers.arxiv_1609_08821.galerkinStiffnessMatrix`. -/
theorem galerkinStiffnessMatrix_def {Nfe : ℕ} (a : Xfe →ₗ[ℝ] Xfe →ₗ[ℝ] ℝ)
    (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) :
    galerkinStiffnessMatrix a φ = Matrix.of fun i j ↦ a (φ j) (φ i) := rfl

/-- Load vector $b_i = b(\varphi_i)$ of a linear functional
$b : X_{\mathrm{fe}} \toₗ[ℝ] \mathbb{R}$ in an orthonormal basis `φ`. -/
@[expose]
def galerkinLoadVector {Nfe : ℕ} (b : Xfe →ₗ[ℝ] ℝ)
    (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) : Fin Nfe → ℝ :=
  fun i ↦ b (φ i)

/-- Definitional formula for `Papers.arxiv_1609_08821.galerkinLoadVector`. -/
theorem galerkinLoadVector_def {Nfe : ℕ} (b : Xfe →ₗ[ℝ] ℝ)
    (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) :
    galerkinLoadVector b φ = fun i ↦ b (φ i) := rfl

/-- When the bilinear form `a` is symmetric (`∀ u v, a u v = a v u`), the stiffness matrix entry
`galerkinStiffnessMatrix a φ i j` equals `a (φ i) (φ j)`. -/
theorem galerkinStiffnessMatrix_symm_entry {Nfe : ℕ} (a : Xfe →ₗ[ℝ] Xfe →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, a u v = a v u) (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) (i j : Fin Nfe) :
    galerkinStiffnessMatrix a φ i j = a (φ i) (φ j) := by
  dsimp only [galerkinStiffnessMatrix, Matrix.of_apply]
  exact hsym (φ j) (φ i)

/-- For $h = \sum_j \mathbf{h}_j \varphi_j$ in an orthonormal basis `φ` of `Xfe`, the discrete
weak variational equation `∀ h', a h h' = b h'` holds if and only if the stiffness matrix-vector
equation `galerkinStiffnessMatrix a φ *ᵥ hvec = galerkinLoadVector b φ` holds. -/
theorem galerkin_weak_iff_mulVec_eq {Nfe : ℕ}
    (a : Xfe →ₗ[ℝ] Xfe →ₗ[ℝ] ℝ) (b : Xfe →ₗ[ℝ] ℝ)
    (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe) (hvec : Fin Nfe → ℝ) :
    (∀ h' : Xfe, a (∑ j : Fin Nfe, hvec j • φ j) h' = b h') ↔
      galerkinStiffnessMatrix a φ *ᵥ hvec = galerkinLoadVector b φ := by
  constructor
  · intro hweak
    ext i
    have hi := hweak (φ i)
    rw [map_sum] at hi
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hi
    simpa [galerkinStiffnessMatrix, galerkinLoadVector, Matrix.mulVec, dotProduct, mul_comm]
      using hi
  · intro hmat h'
    have hh' : h' = ∑ i : Fin Nfe, ⟪φ i, h'⟫_ℝ • φ i := (φ.sum_repr' h').symm
    set hsol : Xfe := ∑ j : Fin Nfe, hvec j • φ j
    rw [hh', map_sum (a hsol), map_sum b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul (a hsol), LinearMap.map_smul b, smul_eq_mul, smul_eq_mul]
    congr 1
    have hi := congrFun hmat i
    simp only [galerkinStiffnessMatrix, galerkinLoadVector, Matrix.mulVec, dotProduct,
      Matrix.of_apply] at hi
    rw [← hi]
    dsimp only [hsol]
    rw [map_sum]
    simp [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- In an orthonormal basis `φ` of `Xfe`, the load vector of the inner-product functional
$h' \mapsto \langle \sum_j s_j \varphi_j, h' \rangle$ equals the coefficient vector `svec`. -/
theorem galerkinLoadVector_inner_eq {Nfe : ℕ} (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe)
    (svec : Fin Nfe → ℝ) :
    galerkinLoadVector (innerSL ℝ (∑ j : Fin Nfe, svec j • φ j)).toLinearMap φ = svec := by
  ext i
  simp only [galerkinLoadVector, ContinuousLinearMap.coe_coe, innerSL_apply_apply, sum_inner,
    real_inner_smul_left]
  rw [Finset.sum_eq_single i]
  · have h1 : ⟪φ i, φ i⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp φ.orthonormal i i).trans (ite_eq_left rfl)
    rw [h1, mul_one]
  · intro j _ hne
    have h0 : ⟪φ j, φ i⟫_ℝ = 0 :=
      (orthonormal_iff_ite.mp φ.orthonormal j i).trans (ite_eq_right hne)
    rw [h0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Given an orthonormal basis `φ` of `Xfe`, a bilinear form `a` whose stiffness matrix
$A = \mathrm{galerkinStiffnessMatrix}\,a\,\varphi$ has invertible determinant, and any target
coefficient vector `hvec`, setting `svec := A *ᵥ hvec` makes $\sum_j \mathbf{h}_j \varphi_j$ the
unique solution in `Xfe` of the discrete weak problem
$a(h_{\mathrm{sol}}, h') = \langle \sum_j s_j \varphi_j, h' \rangle$ ($\forall h' \in
X_{\mathrm{fe}}$). -/
theorem galerkin_source_recovery {Nfe : ℕ}
    (a : Xfe →ₗ[ℝ] Xfe →ₗ[ℝ] ℝ) (φ : OrthonormalBasis (Fin Nfe) ℝ Xfe)
    (hA : IsUnit (galerkinStiffnessMatrix a φ).det) (hvec : Fin Nfe → ℝ) :
    let svec := galerkinStiffnessMatrix a φ *ᵥ hvec
    let b := (innerSL ℝ (∑ j : Fin Nfe, svec j • φ j)).toLinearMap
    (∀ h' : Xfe, a (∑ j : Fin Nfe, hvec j • φ j) h' = b h') ∧
      ∀ hvec' : Fin Nfe → ℝ,
        (∀ h' : Xfe, a (∑ j : Fin Nfe, hvec' j • φ j) h' = b h') → hvec' = hvec := by
  intro svec b
  set A := galerkinStiffnessMatrix a φ
  have hload : galerkinLoadVector b φ = svec := galerkinLoadVector_inner_eq φ svec
  refine ⟨(galerkin_weak_iff_mulVec_eq a b φ hvec).mpr hload.symm, fun hvec' hweak' ↦ ?_⟩
  have hmul' := (galerkin_weak_iff_mulVec_eq a b φ hvec').mp hweak'
  rw [hload] at hmul'
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  calc
    hvec' = (1 : Matrix (Fin Nfe) (Fin Nfe) ℝ) *ᵥ hvec' := (Matrix.one_mulVec hvec').symm
    _ = (A⁻¹ * A) *ᵥ hvec' := by rw [hinv]
    _ = A⁻¹ *ᵥ (A *ᵥ hvec') := (Matrix.mulVec_mulVec hvec' A⁻¹ A).symm
    _ = A⁻¹ *ᵥ (A *ᵥ hvec) := by rw [hmul']
    _ = (A⁻¹ * A) *ᵥ hvec := Matrix.mulVec_mulVec hvec A⁻¹ A
    _ = (1 : Matrix (Fin Nfe) (Fin Nfe) ℝ) *ᵥ hvec := by rw [hinv]
    _ = hvec := Matrix.one_mulVec hvec

end GalerkinAppendix

end Papers.arxiv_1609_08821
