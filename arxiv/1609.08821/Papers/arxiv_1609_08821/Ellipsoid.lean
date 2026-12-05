module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cédric Herzet, Patrick Héas, Angélique Drémeau, "Model Reduction from Partial Observations",
arXiv:1609.08821 (v3), https://arxiv.org/abs/1609.08821. Original paper copyright (c) 2017 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1609_08821.Setup
public import Papers.arxiv_1609_08821.SuitableBases

/-!
# Ellipsoid Characterization of $\mathcal{M}_{\mathrm{prior}} \cap H_h$ and Point Estimates

This module formalizes Sections 4.3–4.4, Example 1, and Appendix A.2 of Cédric Herzet,
Patrick Héas, and Angélique Drémeau, *Model Reduction from Partial Observations*
(`arXiv:1609.08821v3`).

Given finite-dimensional subspaces $V$ (dimension $n$) and $W$ (dimension $m$) of a real Hilbert
space $\mathcal{H}$, a single degenerate-ellipsoid prior $\mathcal{M}_{\mathrm{prior}} =
\{h' : \mathrm{dist}(h', V) \le \hat{\epsilon}\}$, and an observation fiber $H_h = \{h' : P_W h'
= P_W h\}$, we prove:

1. **Exact characterization of $\mathcal{M}_{\mathrm{prior}} \cap H_h$ (Equations (23)–(25),
   Appendix A.2)**:
   $\mathcal{M}_{\mathrm{prior}} \cap H_h = h_{\mathrm{center}}(h) + \mathcal{E}_h$, where
   $h_{\mathrm{center}}(h) = \sum_{j=0}^{q-1} \langle w_j^*, h \rangle \lambda_j^{-1} v_j^* +
   \sum_{j=q}^{m-1} \langle w_j^*, h \rangle w_j^*$ is the unique element of
   $P_V(W) \oplus (W \cap V^\perp)$ in $H_h$, and $\mathcal{E}_h$ consists of all vectors
   $-\sum_{j=p}^{q-1} b_j \lambda_j^{-1} \phi_j + \sum_{j=q}^{n-1} d_j v_j^* + z$ with
   $z \in W^\perp \cap V^\perp$ and $\sum_{j=p}^{q-1} b_j^2 + \|z\|^2 \le \hat{\epsilon}^2 -
   \sum_{j=q}^{m-1} \langle w_j^*, h \rangle^2$.
2. **Chebyshev-center optimality and minimum-norm property of $h_{\mathrm{center}}(h)$
   (Equations (27)–(28), Section 4.4 footnote d)**: by central symmetry of $\mathcal{E}_h$,
   $h_{\mathrm{center}}(h)$ minimizes
   $\sup_{h'' \in \mathcal{M}_{\mathrm{prior}} \cap H_h} \|h'' - h'\|$ over $h' \in \mathcal{H}$
   in `ℝ≥0∞`, is orthogonal to the degenerate subspace $V \cap W^\perp$ (hence has minimum norm
   among $h_{\mathrm{center}}(h) + v$, $v \in V \cap W^\perp$), and for $q = n$, $p < q$ has
   maximum deviation $\lambda_{q-1}^{-1}\sqrt{\hat{\epsilon}^2 - \sum_{j=q}^{m-1}
   \langle w_j^*, h \rangle^2}$.
3. **Example 1**: when $W \perp \mathcal{M}$, $h_{\mathrm{center}}(h) = 0$ on $\mathcal{M}$,
   whereas $\mathcal{M}_{\mathrm{post}} = \mathcal{E}_0$ for nonempty $\mathcal{M}$.

## Main declarations

* `Papers.arxiv_1609_08821.ellipsoidCenter`, `Papers.arxiv_1609_08821.ellipsoidRadiusSq`,
  `Papers.arxiv_1609_08821.ellipsoidDeviation`: $h_{\mathrm{center}}(h)$, residual budget, and
  $\mathcal{E}_h$ (Equations (24)–(25)).
* `Papers.arxiv_1609_08821.ellipsoidCenter_mem_sup`,
  `Papers.arxiv_1609_08821.ellipsoidCenter_mem_obsFiber`,
  `Papers.arxiv_1609_08821.starProjection_ellipsoidCenter`,
  `Papers.arxiv_1609_08821.ellipsoidCenter_unique`,
  `Papers.arxiv_1609_08821.ellipsoidCenter_mem_orthogonal_inf_orthogonal`,
  `Papers.arxiv_1609_08821.norm_ellipsoidCenter_le_add_of_mem_inf_orthogonal`: basis-free
  characterization, uniqueness in $P_V(W) \oplus (W \cap V^\perp) \cap H_h$, orthogonality to
  $V \cap W^\perp$, and minimum-norm property of $h_{\mathrm{center}}(h)$ (Equations (24), (28),
  Section 4.4 footnote d).
* `Papers.arxiv_1609_08821.center_add_deviation_eq_four_way`,
  `Papers.arxiv_1609_08821.norm_sq_starProjection_orthogonal_center_add`,
  `Papers.arxiv_1609_08821.mem_degenerateEllipsoid_inter_obsFiber_iff`: exact Appendix A.2
  characterization $\mathcal{M}_{\mathrm{prior}} \cap H_h = h_{\mathrm{center}}(h) + \mathcal{E}_h$
  (Equations (23), (76)–(77)).
* `Papers.arxiv_1609_08821.neg_mem_ellipsoidDeviation`,
  `Papers.arxiv_1609_08821.ellipsoidCenter_isMin_worstError`: central symmetry of $\mathcal{E}_h$
  and worst-case Chebyshev-center optimality of $h_{\mathrm{center}}(h)$ (Equations (27)–(28)).
* `Papers.arxiv_1609_08821.ellipsoidDeviation_maxNorm_eq_of_eq_finrank`,
  `Papers.arxiv_1609_08821.ellipsoidDeviation_unbounded_of_lt_finrank`: exact maximum deviation from
  the center in the non-degenerate case ($q = n$, $p < q$) and unboundedness when $q < n$.
* `Papers.arxiv_1609_08821.exampleWC_pointEstimates_eq_zero`,
  `Papers.arxiv_1609_08821.exampleWC_posteriorManifold_eq`: Example 1.

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Section 4.3 (Equations (23)–(25), line 679), Appendix A.2 (Equations (74)–(77)):
  `ellipsoidCenter`, `ellipsoidCenter_mem_sup`, `ellipsoidCenter_mem_obsFiber`,
  `starProjection_ellipsoidCenter`, `ellipsoidCenter_unique`, `ellipsoidRadiusSq`,
  `ellipsoidDeviation`, `ellipsoidDeviation_subset_orthogonal`,
  `center_add_deviation_eq_four_way`, `norm_sq_starProjection_orthogonal_center_add`,
  `mem_degenerateEllipsoid_inter_obsFiber_iff`, `ellipsoidDeviation_maxNorm_eq_of_eq_finrank`,
  `ellipsoidDeviation_unbounded_of_lt_finrank`.
* Section 4.4 (Equations (27)–(28), footnote d at line 788, Example 1):
  `ellipsoidCenter_mem_orthogonal_inf_orthogonal`,
  `norm_ellipsoidCenter_le_add_of_mem_inf_orthogonal`, `neg_mem_ellipsoidDeviation`,
  `ellipsoidCenter_isMin_worstError`, `exampleWC_pointEstimates_eq_zero`,
  `exampleWC_posteriorManifold_eq`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_1609_08821

section EllipsoidCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The ellipsoid center $h_{\mathrm{center}}(h)$ associated to finite-dimensional subspaces `V`
and `W` and a vector `h : H`:
$$h_{\mathrm{center}}(h) = \sum_{j=0}^{q-1} \langle w_j^*, h \rangle \lambda_j^{-1} v_j^* +
  \sum_{j=q}^{m-1} \langle w_j^*, h \rangle w_j^*.$$ -/
@[expose]
def ellipsoidCenter (h : H) : H :=
  ∑ j : Fin (Module.finrank ℝ W),
    if hj : (j : ℕ) < posSVCount V W then
      (⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ * (crossSingularValue V W j)⁻¹) •
        ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
    else
      ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H)

/-- Definitional formula for `Papers.arxiv_1609_08821.ellipsoidCenter`. -/
theorem ellipsoidCenter_def (h : H) :
    ellipsoidCenter V W h =
      ∑ j : Fin (Module.finrank ℝ W),
        if hj : (j : ℕ) < posSVCount V W then
          (⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ * (crossSingularValue V W j)⁻¹) •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H) := rfl

@[simp]
theorem ellipsoidCenter_zero : ellipsoidCenter V W 0 = 0 := by
  simp [ellipsoidCenter_def]

/-- The ellipsoid center `ellipsoidCenter V W h` belongs to the orthogonal sum
`W.map V.starProjection.toLinearMap ⊔ (W ⊓ Vᗮ)`. -/
theorem ellipsoidCenter_mem_sup (h : H) :
    ellipsoidCenter V W h ∈ (W.map V.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ) := by
  rw [ellipsoidCenter_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < posSVCount V W
  · rw [dite_eq_left hj]
    have hjV : (j : ℕ) < Module.finrank ℝ V := hj.trans_le (posSVCount_le_finrank_left V W)
    have hpos : 0 < crossSingularValue V W j := (crossSingularValue_pos_iff V W).mpr hj
    have hproj := starProjection_suitableLeftBasis V W j
    rw [dite_eq_left hjV] at hproj
    have hv_mem : ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H) ∈
        W.map V.starProjection.toLinearMap := by
      refine ⟨(crossSingularValue V W j)⁻¹ • ((suitableLeftBasis V W j : W) : H),
        W.smul_mem _ (suitableLeftBasis V W j).2, ?_⟩
      change V.starProjection _ = _
      rw [map_smul, hproj, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hv_mem)
  · rw [dite_eq_right hj]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ ⟨(suitableLeftBasis V W j).2,
      suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_of_not_lt hj)⟩)

/-- The ellipsoid center `ellipsoidCenter V W h` belongs to the observation fiber `obsFiber W h`. -/
theorem ellipsoidCenter_mem_obsFiber (h : H) : ellipsoidCenter V W h ∈ obsFiber W h := by
  rw [mem_obsFiber_iff_forall_orthonormalBasis W (suitableLeftBasis V W)]
  intro i
  rw [ellipsoidCenter_def, inner_sum, Finset.sum_eq_single i]
  · by_cases hi : (i : ℕ) < posSVCount V W
    · have hiV : (i : ℕ) < Module.finrank ℝ V := hi.trans_le (posSVCount_le_finrank_left V W)
      have hpos : 0 < crossSingularValue V W i := (crossSingularValue_pos_iff V W).mpr hi
      rw [dite_eq_left hi, real_inner_smul_right,
        inner_suitableLeftBasis_suitableRightBasis V W i ⟨i, hiV⟩, ite_eq_left rfl, mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
    · have h1 : ⟪((suitableLeftBasis V W i : W) : H), ((suitableLeftBasis V W i : W) : H)⟫_ℝ = 1 :=
        (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal i i).trans (ite_eq_left rfl)
      rw [dite_eq_right hi, real_inner_smul_right, h1, mul_one]
  · intro j _ hne
    by_cases hj : (j : ℕ) < posSVCount V W
    · have hjV : (j : ℕ) < Module.finrank ℝ V := hj.trans_le (posSVCount_le_finrank_left V W)
      have hne_val : (i : ℕ) ≠ j := fun h_eq ↦ hne (Fin.ext h_eq.symm)
      rw [dite_eq_left hj, real_inner_smul_right,
        inner_suitableLeftBasis_suitableRightBasis V W i ⟨j, hjV⟩, ite_eq_right hne_val, mul_zero]
    · have h0 : ⟪((suitableLeftBasis V W i : W) : H), ((suitableLeftBasis V W j : W) : H)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal i j).trans
          (ite_eq_right (Ne.symm hne))
      rw [dite_eq_right hj, real_inner_smul_right, h0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Orthogonal projection of `ellipsoidCenter V W h` onto `W` recovers `W.starProjection h`. -/
@[simp]
theorem starProjection_ellipsoidCenter (h : H) :
    W.starProjection (ellipsoidCenter V W h) = W.starProjection h :=
  (mem_obsFiber_iff W h (ellipsoidCenter V W h)).mp (ellipsoidCenter_mem_obsFiber V W h)

/-- Basis-free uniqueness of `ellipsoidCenter V W h`: it is the unique vector in
`(W.map V.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ)` whose orthogonal projection onto `W` agrees with
`W.starProjection h`. -/
theorem ellipsoidCenter_unique (h c : H)
    (hc_mem : c ∈ (W.map V.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ))
    (hc_proj : W.starProjection c = W.starProjection h) :
    c = ellipsoidCenter V W h := by
  have hd_mem : c - ellipsoidCenter V W h ∈ (W.map V.starProjection.toLinearMap) ⊔ (W ⊓ Vᗮ) :=
    Submodule.sub_mem _ hc_mem (ellipsoidCenter_mem_sup V W h)
  have hd_proj : W.starProjection (c - ellipsoidCenter V W h) = 0 := by
    rw [map_sub, hc_proj, starProjection_ellipsoidCenter, sub_self]
  obtain ⟨u, hu, w', hw', huw'⟩ := Submodule.mem_sup.mp hd_mem
  have hsum0 : W.starProjection u + w' = 0 := by
    rw [← Submodule.starProjection_eq_self_iff.mpr hw'.1, ← map_add, huw', hd_proj]
  have huV : u ∈ V := by rcases hu with ⟨w0, -, rfl⟩; exact V.starProjection_apply_mem w0
  have horth1 : ⟪W.starProjection u, w'⟫_ℝ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp (isOrtho_map_starProjection_inf_orthogonal V W)
      _ ⟨u, huV, rfl⟩ _ hw'
  have hw'0 : w' = 0 := inner_self_eq_zero.mp <| by
    calc
      ⟪w', w'⟫_ℝ = ⟪W.starProjection u + w', w'⟫_ℝ := by rw [inner_add_left, horth1, zero_add]
      _ = 0 := by rw [hsum0, inner_zero_left]
  have hPu0 : W.starProjection u = 0 := by simpa [hw'0] using hsum0
  have hu0 : u = 0 := inner_self_eq_zero.mp <|
    Submodule.isOrtho_iff_inner_eq.mp (isOrtho_map_starProjection_inf_orthogonal W V)
      u hu u ⟨huV, (Submodule.starProjection_apply_eq_zero_iff W).mp hPu0⟩
  exact sub_eq_zero.mp (by rw [← huw', hu0, hw'0, add_zero])

/-- The ellipsoid center `ellipsoidCenter V W h` is orthogonal to the degenerate subspace
`V ⊓ Wᗮ`. -/
theorem ellipsoidCenter_mem_orthogonal_inf_orthogonal (h : H) :
    ellipsoidCenter V W h ∈ (V ⊓ Wᗮ)ᗮ := by
  have hle : (W ⊓ Vᗮ : Submodule ℝ H) ≤ (V ⊓ Wᗮ)ᗮ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal]; exact fun _ hv ↦ Submodule.inner_left_of_mem_orthogonal hy.1 hv.2
  exact sup_le (Submodule.isOrtho_iff_le.mp (isOrtho_map_starProjection_inf_orthogonal W V))
    hle (ellipsoidCenter_mem_sup V W h)

/-- Pythagorean identity and minimum-norm property of `ellipsoidCenter V W h` along the degenerate
subspace `V ⊓ Wᗮ`: for every `v ∈ V ⊓ Wᗮ`,
`‖ellipsoidCenter V W h‖ ^ 2 + ‖v‖ ^ 2 = ‖ellipsoidCenter V W h + v‖ ^ 2` and
`‖ellipsoidCenter V W h‖ ≤ ‖ellipsoidCenter V W h + v‖`. -/
theorem norm_ellipsoidCenter_le_add_of_mem_inf_orthogonal (h : H) {v : H} (hv : v ∈ V ⊓ Wᗮ) :
    ‖ellipsoidCenter V W h‖ ^ 2 + ‖v‖ ^ 2 = ‖ellipsoidCenter V W h + v‖ ^ 2 ∧
      ‖ellipsoidCenter V W h‖ ≤ ‖ellipsoidCenter V W h + v‖ := by
  have hinner : ⟪ellipsoidCenter V W h, v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv (ellipsoidCenter_mem_orthogonal_inf_orthogonal V W h)
  have hpyth : ‖ellipsoidCenter V W h‖ ^ 2 + ‖v‖ ^ 2 = ‖ellipsoidCenter V W h + v‖ ^ 2 := by
    rw [norm_add_sq_real, hinner]; ring
  exact ⟨hpyth, (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by linarith [sq_nonneg ‖v‖])⟩

/-- The residual squared-radius budget
$\hat{\epsilon}^2 - \sum_{j=q}^{m-1} \langle w_j^*, h \rangle^2$ for the intersection of the
degenerate ellipsoid around `V` of width `εhat` with the observation fiber of `h` along `W`. -/
@[expose]
def ellipsoidRadiusSq (εhat : ℝ) (h : H) : ℝ :=
  εhat ^ 2 -
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
      ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ ^ 2

/-- Definitional formula for `Papers.arxiv_1609_08821.ellipsoidRadiusSq`. -/
theorem ellipsoidRadiusSq_def (εhat : ℝ) (h : H) :
    ellipsoidRadiusSq V W εhat h =
      εhat ^ 2 -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ ^ 2 := rfl

@[simp]
theorem ellipsoidRadiusSq_zero (εhat : ℝ) : ellipsoidRadiusSq V W εhat 0 = εhat ^ 2 := by
  simp [ellipsoidRadiusSq_def]

/-- The centered ellipsoid deviation set $\mathcal{E}_h$: all vectors of the form
$$-\sum_{j=p}^{q-1} b_j \lambda_j^{-1} \phi_j + \sum_{j=q}^{n-1} d_j v_j^* + z$$
with $z \in W^\perp \cap V^\perp$ and
$\sum_{j=p}^{q-1} b_j^2 + \|z\|^2 \le \hat{\epsilon}^2 - \sum_{j=q}^{m-1} \langle w_j^*, h
\rangle^2$. -/
@[expose]
def ellipsoidDeviation (εhat : ℝ) (h : H) : Set H :=
  {y : H | ∃ (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H),
    z ∈ Wᗮ ⊓ Vᗮ ∧
    (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤
      ellipsoidRadiusSq V W εhat h ∧
    y = -(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
            d j • ((suitableRightBasis V W j : V) : H)) +
        z}

/-- Definitional formula for `Papers.arxiv_1609_08821.ellipsoidDeviation`. -/
theorem ellipsoidDeviation_def (εhat : ℝ) (h : H) :
    ellipsoidDeviation V W εhat h =
      {y : H | ∃ (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H),
        z ∈ Wᗮ ⊓ Vᗮ ∧
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤
          ellipsoidRadiusSq V W εhat h ∧
        y = -(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
                (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
            (∑ j ∈ Finset.univ.filter
                (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
                d j • ((suitableRightBasis V W j : V) : H)) +
            z} := rfl

/-- Central symmetry of $\mathcal{E}_h$: $y \in \mathcal{E}_h \implies -y \in \mathcal{E}_h$. -/
theorem neg_mem_ellipsoidDeviation {εhat : ℝ} {h y : H}
    (hy : y ∈ ellipsoidDeviation V W εhat h) :
    -y ∈ ellipsoidDeviation V W εhat h := by
  rcases hy with ⟨b, d, z, hz, hrad, rfl⟩
  refine ⟨fun j ↦ -b j, fun j ↦ -d j, -z, (Wᗮ ⊓ Vᗮ).neg_mem hz, ?_, ?_⟩
  · simpa [neg_sq, norm_neg] using hrad
  · simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, neg_neg]
    abel

/-- Every vector of $\mathcal{E}_h$ lies in $W^\perp$. -/
theorem ellipsoidDeviation_subset_orthogonal (εhat : ℝ) (h : H) :
    ellipsoidDeviation V W εhat h ⊆ (Wᗮ : Set H) := by
  rintro _ ⟨b, d, z, hz, -, rfl⟩
  refine Wᗮ.add_mem (Wᗮ.add_mem (Wᗮ.neg_mem ?_) ?_) hz.1
  · refine Submodule.sum_mem Wᗮ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact Wᗮ.smul_mem _ (ellipsoidAxis_mem_orthogonal V W hj.1 hj.2)
  · refine Submodule.sum_mem Wᗮ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    exact Wᗮ.smul_mem _ (suitableRightBasis_mem_orthogonal_of_posSVCount_le V W hj.2)

/-- For $p \le j < q$, the single-index relation
$\lambda_j^{-1} v_j^* = w_j^* + \lambda_j^{-1} \sqrt{1 - \lambda_j^2}\, \phi_j$. -/
private theorem inv_sv_smul_suitableRightBasis {j : ℕ}
    (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    let hjV : j < Module.finrank ℝ V := hq.trans_le (posSVCount_le_finrank_left V W)
    let hjW : j < Module.finrank ℝ W := hq.trans_le (posSVCount_le_finrank_right V W)
    let lam := crossSingularValue V W j
    lam⁻¹ • ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H) =
      ((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H) +
        (lam⁻¹ * Real.sqrt (1 - lam ^ 2)) • ellipsoidAxis V W j := by
  intro hjV hjW lam
  have hlam_pos : 0 < lam := (crossSingularValue_pos_iff V W).mpr hq
  have hsq_pos : 0 < Real.sqrt (1 - lam ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_crossSingularValue_sq_pos V W hp)
  have hv_eq : ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H) =
      lam • ((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H) +
        Real.sqrt (1 - lam ^ 2) • ellipsoidAxis V W j := by
    rw [ellipsoidAxis_eq V W hp hq, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
    abel
  rw [hv_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]

/-- Key algebraic rewrite for `ellipsoidCenter V W h + y` in the four-way orthogonal basis:
for any $b : \mathbb{N} \to \mathbb{R}$, $d : \mathrm{Fin}\,n \to \mathbb{R}$, and $z \in H$,
$$h_{\mathrm{center}}(h) - \sum_{j=p}^{q-1} b_j \lambda_j^{-1} \phi_j +
  \sum_{j=q}^{n-1} d_j v_j^* + z
  = \sum_{j=0}^{m-1} \langle w_j^*, h \rangle w_j^* +
    \sum_{j=p}^{q-1} \lambda_j^{-1}(\langle w_j^*, h \rangle \sqrt{1 - \lambda_j^2} - b_j) \phi_j
    + z + \sum_{j=q}^{n-1} d_j v_j^*.$$ -/
theorem center_add_deviation_eq_four_way (h : H)
    (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) :
    ellipsoidCenter V W h +
      (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
       (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          d j • ((suitableRightBasis V W j : V) : H)) + z) =
      (∑ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H)) +
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (if hjW : j < Module.finrank ℝ W then
          (crossSingularValue V W j)⁻¹ *
            (⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
              Real.sqrt (1 - crossSingularValue V W j ^ 2) - b j)
        else 0) • ellipsoidAxis V W j) +
      z +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        d j • ((suitableRightBasis V W j : V) : H)) := by
  -- Express `ellipsoidCenter V W h` as `∑ j, α_j w_j* + ∑_{p ≤ j < q} α_j λ_j⁻¹ √(1-λ_j²) φ_j`.
  have hcenter :
      ellipsoidCenter V W h =
        (∑ j : Fin (Module.finrank ℝ W),
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H)) +
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
              ((crossSingularValue V W j)⁻¹ * Real.sqrt (1 - crossSingularValue V W j ^ 2))
          else 0) • ellipsoidAxis V W j) := by
    -- Rewrite the `Ico p q` sum as a sum over `Fin (finrank ℝ W)` via indicator.
    have hIco_eq :
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
              ((crossSingularValue V W j)⁻¹ * Real.sqrt (1 - crossSingularValue V W j ^ 2))
          else 0) • ellipsoidAxis V W j) =
        ∑ j : Fin (Module.finrank ℝ W),
          if unitSVCount V W ≤ (j : ℕ) ∧ (j : ℕ) < posSVCount V W then
            (⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ *
              ((crossSingularValue V W j)⁻¹ * Real.sqrt (1 - crossSingularValue V W j ^ 2))) •
              ellipsoidAxis V W j
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W)) ↦
          (⟨j, (Finset.mem_Ico.mp hj).2.trans_le (posSVCount_le_finrank_right V W)⟩ :
            Fin (Module.finrank ℝ W))) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      · intro j1 _ j2 _ heq
        exact congrArg Fin.val heq
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨j.1, Finset.mem_Ico.mpr hj.2, Fin.ext rfl⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hjW : j < Module.finrank ℝ W := hj.2.trans_le (posSVCount_le_finrank_right V W)
        rw [dite_eq_left hjW]
    rw [ellipsoidCenter_def, hIco_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hq : (j : ℕ) < posSVCount V W
    · rw [dite_eq_left hq]
      by_cases hp : (j : ℕ) < unitSVCount V W
      · have hnot : ¬ (unitSVCount V W ≤ (j : ℕ) ∧ (j : ℕ) < posSVCount V W) := by omega
        rw [ite_eq_right hnot, add_zero]
        have h1 : crossSingularValue V W j = 1 := (crossSingularValue_eq_one_iff V W).mpr hp
        have heq := suitableLeftBasis_eq_suitableRightBasis_of_lt_unitSVCount V W hp
        rw [h1, inv_one, mul_one, ← heq]
      · have hp_ge : unitSVCount V W ≤ (j : ℕ) := Nat.le_of_not_lt hp
        rw [ite_eq_left ⟨hp_ge, hq⟩]
        have hrel := inv_sv_smul_suitableRightBasis V W hp_ge hq
        rw [mul_smul, hrel, smul_add, smul_smul]
    · have hnot : ¬ (unitSVCount V W ≤ (j : ℕ) ∧ (j : ℕ) < posSVCount V W) := by omega
      rw [dite_eq_right hq, ite_eq_right hnot, add_zero]
  rw [hcenter]
  have hsub_sum :
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (if hjW : j < Module.finrank ℝ W then
          ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
            ((crossSingularValue V W j)⁻¹ * Real.sqrt (1 - crossSingularValue V W j ^ 2))
        else 0) • ellipsoidAxis V W j) -
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) =
      ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (if hjW : j < Module.finrank ℝ W then
          (crossSingularValue V W j)⁻¹ *
            (⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
              Real.sqrt (1 - crossSingularValue V W j ^ 2) - b j)
        else 0) • ellipsoidAxis V W j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hjW : j < Module.finrank ℝ W := hj.2.trans_le (posSVCount_le_finrank_right V W)
    rw [dite_eq_left hjW, dite_eq_left hjW, ← sub_smul]
    congr 1
    ring
  rw [← hsub_sum]
  abel

/-- Projection of `ellipsoidAxis V W j` ($p \le j < q$) onto $V^\perp$:
$P_{V^\perp}(\phi_j) = -\lambda_j (1 - \lambda_j^2)^{-1/2} (w_j^* - \lambda_j v_j^*)$. -/
private theorem starProjection_orthogonal_prior_ellipsoidAxis {j : ℕ}
    (hp : unitSVCount V W ≤ j) (hq : j < posSVCount V W) :
    let hjV : j < Module.finrank ℝ V := hq.trans_le (posSVCount_le_finrank_left V W)
    let hjW : j < Module.finrank ℝ W := hq.trans_le (posSVCount_le_finrank_right V W)
    let lam := crossSingularValue V W j
    Vᗮ.starProjection (ellipsoidAxis V W j) =
      (-(lam * (Real.sqrt (1 - lam ^ 2))⁻¹)) •
        (((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H) -
          lam • ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)) := by
  intro hjV hjW lam
  rw [ellipsoidAxis_eq V W hp hq, map_smul, map_sub, map_smul]
  have hv0 : Vᗮ.starProjection ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr
      (Submodule.le_orthogonal_orthogonal V (suitableRightBasis V W ⟨j, hjV⟩).2)
  have hw := starProjection_orthogonal_suitableLeftBasis V W ⟨j, hjW⟩
  rw [ite_eq_right (not_lt.mpr hp), dite_eq_left hq] at hw
  rw [hv0, hw, zero_sub, smul_neg, neg_smul, smul_smul, mul_comm]

/-- For $i, j < q$, the vectors $u_j = w_j^* - \lambda_j v_j^*$ are pairwise orthogonal with
squared norm $1 - \lambda_j^2$. -/
private theorem inner_dualUnnorm {i j : ℕ}
    (hqi : i < posSVCount V W) (hqj : j < posSVCount V W) :
    let hiV : i < Module.finrank ℝ V := hqi.trans_le (posSVCount_le_finrank_left V W)
    let hiW : i < Module.finrank ℝ W := hqi.trans_le (posSVCount_le_finrank_right V W)
    let hjV : j < Module.finrank ℝ V := hqj.trans_le (posSVCount_le_finrank_left V W)
    let hjW : j < Module.finrank ℝ W := hqj.trans_le (posSVCount_le_finrank_right V W)
    ⟪((suitableLeftBasis V W ⟨i, hiW⟩ : W) : H) -
        crossSingularValue V W i • ((suitableRightBasis V W ⟨i, hiV⟩ : V) : H),
      ((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H) -
        crossSingularValue V W j • ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)⟫_ℝ =
      if i = j then 1 - crossSingularValue V W i ^ 2 else 0 := by
  intro hiV hiW hjV hjW
  have hww : ⟪((suitableLeftBasis V W ⟨i, hiW⟩ : W) : H),
      ((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H)⟫_ℝ = if i = j then 1 else 0 := by
    simpa [Fin.ext_iff] using
      orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal ⟨i, hiW⟩ ⟨j, hjW⟩
  have hvv : ⟪((suitableRightBasis V W ⟨i, hiV⟩ : V) : H),
      ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)⟫_ℝ = if i = j then 1 else 0 := by
    simpa [Fin.ext_iff] using
      orthonormal_iff_ite.mp (suitableRightBasis V W).orthonormal ⟨i, hiV⟩ ⟨j, hjV⟩
  have hwv : ⟪((suitableLeftBasis V W ⟨i, hiW⟩ : W) : H),
      ((suitableRightBasis V W ⟨j, hjV⟩ : V) : H)⟫_ℝ =
      if i = j then crossSingularValue V W i else 0 :=
    inner_suitableLeftBasis_suitableRightBasis V W ⟨i, hiW⟩ ⟨j, hjV⟩
  have hvw : ⟪((suitableRightBasis V W ⟨i, hiV⟩ : V) : H),
      ((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H)⟫_ℝ =
      if j = i then crossSingularValue V W j else 0 := by
    rw [real_inner_comm]
    exact inner_suitableLeftBasis_suitableRightBasis V W ⟨j, hjW⟩ ⟨i, hiV⟩
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    hww, hvv, hwv, hvw]
  rcases eq_or_ne i j with rfl | hne
  · simp only [↓reduceIte]; ring
  · simp [hne, Ne.symm hne]

/-- Exact squared norm of $P_{V^\perp}(h_{\mathrm{center}}(h) + y)$ for
$y = -\sum_{p \le j < q} b_j \lambda_j^{-1} \phi_j + \sum_{q \le j < n} d_j v_j^* + z$
with $z \in W^\perp \cap V^\perp$:
$$\left\|P_{V^\perp}(h_{\mathrm{center}}(h) + y)\right\|^2 =
  \sum_{j=p}^{q-1} b_j^2 + \sum_{j=q}^{m-1} \langle w_j^*, h \rangle^2 + \|z\|^2.$$ -/
theorem norm_sq_starProjection_orthogonal_center_add (h : H)
    (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) (hz : z ∈ Wᗮ ⊓ Vᗮ) :
    ‖Vᗮ.starProjection
        (ellipsoidCenter V W h +
          (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
              (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
           (∑ j ∈ Finset.univ.filter
              (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
              d j • ((suitableRightBasis V W j : V) : H)) + z))‖ ^ 2 =
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
        ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ ^ 2) +
      ‖z‖ ^ 2 := by
  have hPv_v (k : Fin (Module.finrank ℝ V)) :
      Vᗮ.starProjection ((suitableRightBasis V W k : V) : H) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr
      (Submodule.le_orthogonal_orthogonal V (suitableRightBasis V W k).2)
  have hPv_z : Vᗮ.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz.2
  have hPv_center :
      Vᗮ.starProjection (ellipsoidCenter V W h) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H) := by
    rw [ellipsoidCenter_def, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < posSVCount V W
    · rw [dite_eq_left hj, ite_eq_right (not_le.mpr hj), map_smul, hPv_v, smul_zero]
    · rw [dite_eq_right hj, ite_eq_left (Nat.le_of_not_lt hj), map_smul,
        Submodule.starProjection_eq_self_iff.mpr
          (suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W (Nat.le_of_not_lt hj))]
  have hPv_phi :
      Vᗮ.starProjection
          (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
              (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j)) =
        ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hq : j < posSVCount V W then
            (b j * (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹) •
              (((suitableLeftBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H)
                - crossSingularValue V W j •
                  ((suitableRightBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_left V W)⟩ : V) :
                    H))
          else 0) := by
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [dite_eq_left hj.2, map_smul,
      starProjection_orthogonal_prior_ellipsoidAxis V W hj.1 hj.2, smul_smul, ← neg_smul]
    congr 1
    have hlam_pos : 0 < crossSingularValue V W j := (crossSingularValue_pos_iff V W).mpr hj.2
    field_simp [hlam_pos.ne']
  have hPv_d :
      Vᗮ.starProjection
          (∑ j ∈ Finset.univ.filter
              (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
              d j • ((suitableRightBasis V W j : V) : H)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, hPv_v, smul_zero]
  set T1 : H :=
    ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
      (if hq : j < posSVCount V W then
        (b j * (Real.sqrt (1 - crossSingularValue V W j ^ 2))⁻¹) •
          (((suitableLeftBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_right V W)⟩ : W) : H) -
            crossSingularValue V W j •
              ((suitableRightBasis V W ⟨j, hq.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H))
      else 0)
  set T2 : H :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
      ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ • ((suitableLeftBasis V W j : W) : H)
  have hproj_eq :
      Vᗮ.starProjection
          (ellipsoidCenter V W h +
            (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
                (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
             (∑ j ∈ Finset.univ.filter
                (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
                d j • ((suitableRightBasis V W j : V) : H)) + z)) =
        T1 + T2 + z := by
    rw [map_add, map_add, map_add, hPv_center, hPv_phi, hPv_d, hPv_z]
    abel
  rw [hproj_eq]
  have hT1_in : T1 ∈ V ⊔ W := Submodule.sum_mem (V ⊔ W) fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rw [dite_eq_left hj.2]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.mem_sup_right (suitableLeftBasis V W _).2
    · exact Submodule.mem_sup_left (V.smul_mem _ (suitableRightBasis V W _).2)
  have hT2_in : T2 ∈ W := Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (suitableLeftBasis V W j).2
  have hzVW : z ∈ (V ⊔ W)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hu1 hz.2,
      Submodule.inner_right_of_mem_orthogonal hu2 hz.1, add_zero]
  have h1z : ⟪T1, z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hT1_in hzVW
  have h2z : ⟪T2, z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hT2_in hz.1
  have h12 : ⟪T1, T2⟫_ℝ = 0 := by
    simp only [T1, T2, sum_inner, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Ico] at hi
    rw [dite_eq_left hi.2, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left]
    have hne : i ≠ (j : ℕ) := by omega
    have hneFin : (⟨i, hi.2.trans_le (posSVCount_le_finrank_right V W)⟩ :
        Fin (Module.finrank ℝ W)) ≠ j := fun h ↦ hne (congrArg Fin.val h)
    have hww : ⟪((suitableLeftBasis V W ⟨i, hi.2.trans_le (posSVCount_le_finrank_right V W)⟩ : W) :
        H), ((suitableLeftBasis V W j : W) : H)⟫_ℝ = 0 :=
      (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal _ j).trans (ite_eq_right hneFin)
    have hvw : ⟪((suitableRightBasis V W ⟨i, hi.2.trans_le (posSVCount_le_finrank_left V W)⟩ : V) :
        H), ((suitableLeftBasis V W j : W) : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [Ne.symm hne] using inner_suitableLeftBasis_suitableRightBasis V W j
        ⟨i, hi.2.trans_le (posSVCount_le_finrank_left V W)⟩
    rw [hww, hvw]
    ring
  have hsplit : ‖T1 + T2 + z‖ ^ 2 = ‖T1‖ ^ 2 + ‖T2‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, h12, h1z, h2z]
    ring
  have hnorm1 : ‖T1‖ ^ 2 = ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [T1, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [Finset.sum_eq_single i]
    · rw [dite_eq_left hi.2, real_inner_smul_left, real_inner_smul_right,
        inner_dualUnnorm V W hi.2 hi.2, ite_eq_left rfl]
      have hpos : 0 < 1 - crossSingularValue V W i ^ 2 :=
        one_sub_crossSingularValue_sq_pos V W hi.1
      have hsq : Real.sqrt (1 - crossSingularValue V W i ^ 2) ^ 2 =
          1 - crossSingularValue V W i ^ 2 := Real.sq_sqrt hpos.le
      have hne0 : Real.sqrt (1 - crossSingularValue V W i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne0]
      rw [hsq]
    · intro j hj hne
      rw [Finset.mem_Ico] at hj
      rw [dite_eq_left hj.2, dite_eq_left hi.2, real_inner_smul_left, real_inner_smul_right,
        inner_dualUnnorm V W hj.2 hi.2, ite_eq_right hne]
      ring
    · intro hnot
      exact absurd (Finset.mem_Ico.mpr hi) hnot
  have hnorm2 : ‖T2‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
        ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [T2, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · have h1 : ⟪((suitableLeftBasis V W i : W) : H),
          ((suitableLeftBasis V W i : W) : H)⟫_ℝ = 1 :=
        (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal i i).trans (ite_eq_left rfl)
      rw [h1]; ring
    · intro j _ hne
      have h0 : ⟪((suitableLeftBasis V W j : W) : H),
          ((suitableLeftBasis V W i : W) : H)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal j i).trans (ite_eq_right hne)
      rw [h0]; ring
    · intro hnot; exact absurd hi hnot
  rw [hsplit, hnorm1, hnorm2]

/-- In a complete real inner product space `H`, for finite-dimensional subspaces `V` and `W` and
$\hat{\epsilon} \ge 0$, an element `h'` belongs to `degenerateEllipsoid V εhat ∩ obsFiber W h` if
and only if `h' = ellipsoidCenter V W h + y` for some `y ∈ ellipsoidDeviation V W εhat h`. -/
theorem mem_degenerateEllipsoid_inter_obsFiber_iff [CompleteSpace H]
    {εhat : ℝ} (hεhat : 0 ≤ εhat) (h h' : H) :
    h' ∈ degenerateEllipsoid V εhat ∩ obsFiber W h ↔
      ∃ y ∈ ellipsoidDeviation V W εhat h, h' = ellipsoidCenter V W h + y := by
  have hZproj : (Wᗮ ⊓ Vᗮ).HasOrthogonalProjection := hasOrthogonalProjection_inf_orthogonal V W
  constructor
  · rintro ⟨hmemV, hmemH⟩
    have hdecomp := four_way_vector_decomposition V W h'
    have hα : ∀ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), h'⟫_ℝ =
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ :=
      (mem_obsFiber_iff_forall_orthonormalBasis W (suitableLeftBasis V W) h h').mp hmemH
    let b : ℕ → ℝ := fun j ↦
      if hjW : j < Module.finrank ℝ W then
        ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), h⟫_ℝ *
          Real.sqrt (1 - crossSingularValue V W j ^ 2) -
          crossSingularValue V W j * ⟪ellipsoidAxis V W j, h'⟫_ℝ
      else 0
    let d : Fin (Module.finrank ℝ V) → ℝ := fun j ↦ ⟪((suitableRightBasis V W j : V) : H), h'⟫_ℝ
    let z : H := (Wᗮ ⊓ Vᗮ).starProjection h'
    have hz : z ∈ Wᗮ ⊓ Vᗮ := (Wᗮ ⊓ Vᗮ).starProjection_apply_mem h'
    let y : H :=
      -(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          d j • ((suitableRightBasis V W j : V) : H)) + z
    have hh'_eq : h' = ellipsoidCenter V W h + y := by
      rw [center_add_deviation_eq_four_way V W h b d z]
      rw [hdecomp]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ by rw [hα j]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hjW : j < Module.finrank ℝ W := hj.2.trans_le (posSVCount_le_finrank_right V W)
            have hlam_pos : 0 < crossSingularValue V W j :=
              (crossSingularValue_pos_iff V W).mpr hj.2
            dsimp only [b]
            rw [dite_eq_left hjW, dite_eq_left hjW]
            congr 1
            field_simp [hlam_pos.ne']
            ring
    have hnorm_sq : ‖Vᗮ.starProjection h'‖ ^ 2 ≤ εhat ^ 2 := by
      have hnorm : ‖Vᗮ.starProjection h'‖ ≤ εhat :=
        (mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection V εhat h').mp hmemV
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [hh'_eq] at hnorm_sq
    rw [norm_sq_starProjection_orthogonal_center_add V W h b d z hz] at hnorm_sq
    refine ⟨y, ⟨b, d, z, hz, ?_, rfl⟩, hh'_eq⟩
    rw [ellipsoidRadiusSq_def]
    linarith
  · rintro ⟨y, ⟨b, d, z, hz, hrad, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_degenerateEllipsoid_iff_norm_orthogonal_starProjection]
      have hsq : ‖Vᗮ.starProjection
          (ellipsoidCenter V W h +
            (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
                (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
             (∑ j ∈ Finset.univ.filter
                (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
                d j • ((suitableRightBasis V W j : V) : H)) + z))‖ ^ 2 ≤ εhat ^ 2 := by
        rw [norm_sq_starProjection_orthogonal_center_add V W h b d z hz]
        rw [ellipsoidRadiusSq_def] at hrad
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hεhat two_ne_zero).mp hsq
    · rw [mem_obsFiber_iff_forall_orthonormalBasis W (suitableLeftBasis V W)]
      intro j
      rw [center_add_deviation_eq_four_way V W h b d z]
      have horth_phi :
          ⟪((suitableLeftBasis V W j : W) : H),
            ∑ k ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
              (if hkW : k < Module.finrank ℝ W then
                (crossSingularValue V W k)⁻¹ *
                  (⟪((suitableLeftBasis V W ⟨k, hkW⟩ : W) : H), h⟫_ℝ *
                    Real.sqrt (1 - crossSingularValue V W k ^ 2) - b k)
              else 0) • ellipsoidAxis V W k⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [real_inner_smul_right, real_inner_comm,
          inner_ellipsoidAxis_suitableLeftBasis V W hk.1 hk.2 j, mul_zero]
      have horth_z : ⟪((suitableLeftBasis V W j : W) : H), z⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (suitableLeftBasis V W j).2 hz.1
      have horth_d :
          ⟪((suitableLeftBasis V W j : W) : H),
            ∑ k ∈ Finset.univ.filter
              (fun k : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (k : ℕ)),
              d k • ((suitableRightBasis V W k : V) : H)⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        rw [real_inner_smul_right,
          Submodule.inner_right_of_mem_orthogonal (suitableLeftBasis V W j).2
            (suitableRightBasis_mem_orthogonal_of_posSVCount_le V W hk.2), mul_zero]
      rw [inner_add_right, inner_add_right, inner_add_right, horth_phi, horth_z, horth_d,
        add_zero, add_zero, add_zero, inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_right]
        have h1 : ⟪((suitableLeftBasis V W j : W) : H),
            ((suitableLeftBasis V W j : W) : H)⟫_ℝ = 1 :=
          (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal j j).trans (ite_eq_left rfl)
        rw [h1, mul_one]
      · intro k _ hne
        rw [real_inner_smul_right]
        have h0 : ⟪((suitableLeftBasis V W j : W) : H),
            ((suitableLeftBasis V W k : W) : H)⟫_ℝ = 0 :=
          (orthonormal_iff_ite.mp (suitableLeftBasis V W).orthonormal j k).trans
            (ite_eq_right (Ne.symm hne))
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Chebyshev-center optimality of `ellipsoidCenter V W h`: in a complete real inner product space
`H` with $\hat{\epsilon} \ge 0$, for every $h' \in H$ the worst-case distance over
$\mathcal{M}_{\mathrm{prior}} \cap H_h$ from $h_{\mathrm{center}}(h)$ is at most the worst-case
distance from $h'$:
$$\sup_{h'' \in \mathcal{M}_{\mathrm{prior}} \cap H_h} \|h'' - h_{\mathrm{center}}(h)\|
  \le \sup_{h'' \in \mathcal{M}_{\mathrm{prior}} \cap H_h} \|h'' - h'\|.$$ -/
theorem ellipsoidCenter_isMin_worstError [CompleteSpace H] {εhat : ℝ} (hεhat : 0 ≤ εhat)
    (h h' : H) :
    (⨆ h'' ∈ degenerateEllipsoid V εhat ∩ obsFiber W h,
        ENNReal.ofReal ‖h'' - ellipsoidCenter V W h‖) ≤
      ⨆ h'' ∈ degenerateEllipsoid V εhat ∩ obsFiber W h, ENNReal.ofReal ‖h'' - h'‖ := by
  refine iSup₂_le fun h'' hh'' ↦ ?_
  obtain ⟨y, hy, rfl⟩ := (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h h'').mp hh''
  have hnegy_mem : ellipsoidCenter V W h + (-y) ∈ degenerateEllipsoid V εhat ∩ obsFiber W h :=
    (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h _).mpr
      ⟨-y, neg_mem_ellipsoidDeviation V W hy, rfl⟩
  have htri : ‖y‖ ≤ max ‖ellipsoidCenter V W h + y - h'‖ ‖ellipsoidCenter V W h + (-y) - h'‖ := by
    have h2y : (2 : ℝ) • y = (ellipsoidCenter V W h + y - h') -
        (ellipsoidCenter V W h + (-y) - h') := by
      rw [two_smul]; abel
    have hnorm2 : 2 * ‖y‖ ≤ ‖ellipsoidCenter V W h + y - h'‖ +
        ‖ellipsoidCenter V W h + (-y) - h'‖ := by
      calc
        2 * ‖y‖ = ‖(2 : ℝ) • y‖ := by rw [norm_smul, Real.norm_ofNat]
        _ = ‖(ellipsoidCenter V W h + y - h') - (ellipsoidCenter V W h + (-y) - h')‖ := by
              rw [h2y]
        _ ≤ ‖ellipsoidCenter V W h + y - h'‖ + ‖ellipsoidCenter V W h + (-y) - h'‖ :=
              norm_sub_le _ _
    have hmax1 := le_max_left ‖ellipsoidCenter V W h + y - h'‖
      ‖ellipsoidCenter V W h + (-y) - h'‖
    have hmax2 := le_max_right ‖ellipsoidCenter V W h + y - h'‖
      ‖ellipsoidCenter V W h + (-y) - h'‖
    linarith
  rw [add_sub_cancel_left]
  calc
    ENNReal.ofReal ‖y‖
        ≤ ENNReal.ofReal (max ‖ellipsoidCenter V W h + y - h'‖
            ‖ellipsoidCenter V W h + (-y) - h'‖) := ENNReal.ofReal_le_ofReal htri
    _ = max (ENNReal.ofReal ‖ellipsoidCenter V W h + y - h'‖)
            (ENNReal.ofReal ‖ellipsoidCenter V W h + (-y) - h'‖) := by
          rw [ENNReal.ofReal_max]
    _ ≤ ⨆ x ∈ degenerateEllipsoid V εhat ∩ obsFiber W h, ENNReal.ofReal ‖x - h'‖ := by
          refine max_le ?_ ?_
          · exact le_biSup (fun x ↦ ENNReal.ofReal ‖x - h'‖) hh''
          · exact le_biSup (fun x ↦ ENNReal.ofReal ‖x - h'‖) hnegy_mem

/-- Exact maximum deviation of $\mathcal{E}_h$ when $q = \dim V$, $p < q$, and the residual budget
$R = \hat{\epsilon}^2 - \sum_{j=q}^{m-1} \langle w_j^*, h \rangle^2$ is nonnegative: every
$y \in \mathcal{E}_h$ satisfies $\|y\| \le \lambda_{q-1}^{-1} \sqrt{R}$, and this bound is attained
at $y = -\lambda_{q-1}^{-1}\sqrt{R}\,\phi_{q-1} \in \mathcal{E}_h$. -/
theorem ellipsoidDeviation_maxNorm_eq_of_eq_finrank {εhat : ℝ} {h : H}
    (hqn : posSVCount V W = Module.finrank ℝ V) (hpq : unitSVCount V W < posSVCount V W)
    (hR : 0 ≤ ellipsoidRadiusSq V W εhat h) :
    (∀ y ∈ ellipsoidDeviation V W εhat h,
        ‖y‖ ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ *
          Real.sqrt (ellipsoidRadiusSq V W εhat h)) ∧
      (∃ y ∈ ellipsoidDeviation V W εhat h,
        ‖y‖ = (crossSingularValue V W (posSVCount V W - 1))⁻¹ *
          Real.sqrt (ellipsoidRadiusSq V W εhat h)) := by
  have hq_pos : 0 < posSVCount V W := Nat.zero_le _ |>.trans_lt hpq
  have hq1_lt : posSVCount V W - 1 < posSVCount V W := Nat.sub_lt hq_pos Nat.one_pos
  have hq1_ge_p : unitSVCount V W ≤ posSVCount V W - 1 := Nat.le_sub_one_of_lt hpq
  have hlam_min_pos : 0 < crossSingularValue V W (posSVCount V W - 1) :=
    (crossSingularValue_pos_iff V W).mpr hq1_lt
  have hlam_min_le_one : crossSingularValue V W (posSVCount V W - 1) ≤ 1 :=
    crossSingularValue_le_one V W _
  have hinv_ge_one : 1 ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ :=
    (one_le_inv₀ hlam_min_pos).mpr hlam_min_le_one
  constructor
  · rintro _ ⟨b, d, z, hz, hrad, rfl⟩
    have hd_empty :
        Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      omega
    rw [hd_empty, Finset.sum_empty, add_zero]
    have hnorm_sq :
        ‖-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) + z‖ ^ 2 =
          (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) ^ 2) + ‖z‖ ^ 2 := by
      have hcomb := norm_sq_four_way_combination V W 0
        (fun j ↦ -(b j * (crossSingularValue V W j)⁻¹)) z hz 0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
        zero_pow two_ne_zero, neg_smul, Finset.sum_neg_distrib, neg_sq] at hcomb
      exact hcomb
    have hsq_bound :
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (b j * (crossSingularValue V W j)⁻¹) ^ 2) + ‖z‖ ^ 2 ≤
        ((crossSingularValue V W (posSVCount V W - 1))⁻¹ *
          Real.sqrt (ellipsoidRadiusSq V W εhat h)) ^ 2 := by
      have hsum_le :
          ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) ^ 2 ≤
          (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 *
            ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hlam_j_pos : 0 < crossSingularValue V W j := (crossSingularValue_pos_iff V W).mpr hj.2
        have hle : crossSingularValue V W (posSVCount V W - 1) ≤ crossSingularValue V W j :=
          crossSingularValue_antitone V W (Nat.le_sub_one_of_lt hj.2)
        have hinv_le : (crossSingularValue V W j)⁻¹ ≤
            (crossSingularValue V W (posSVCount V W - 1))⁻¹ :=
          inv_anti₀ hlam_min_pos hle
        rw [mul_pow, mul_comm (b j ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr hlam_j_pos.le) hinv_le 2) (sq_nonneg _)
      have hz_le : ‖z‖ ^ 2 ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 * ‖z‖ ^ 2 := by
        have h1 : (1 : ℝ) ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 := by
          nlinarith
        nlinarith [sq_nonneg ‖z‖]
      rw [mul_pow, Real.sq_sqrt hR]
      calc
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) ^ 2) + ‖z‖ ^ 2
            ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 *
                (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) +
              (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 * ‖z‖ ^ 2 :=
              add_le_add hsum_le hz_le
        _ = (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 *
              ((∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2) := by
              ring
        _ ≤ (crossSingularValue V W (posSVCount V W - 1))⁻¹ ^ 2 * ellipsoidRadiusSq V W εhat h :=
              mul_le_mul_of_nonneg_left hrad (sq_nonneg _)
    rw [← hnorm_sq] at hsq_bound
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_bound
  · let b : ℕ → ℝ := fun j ↦
      if j = posSVCount V W - 1 then Real.sqrt (ellipsoidRadiusSq V W εhat h) else 0
    refine ⟨-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        (0 : ℝ) • ((suitableRightBasis V W j : V) : H)) + 0, ?_, ?_⟩
    · refine ⟨b, 0, 0, (Wᗮ ⊓ Vᗮ).zero_mem, ?_, rfl⟩
      rw [norm_zero, zero_pow two_ne_zero, add_zero]
      rw [Finset.sum_eq_single (posSVCount V W - 1)]
      · simp [b, Real.sq_sqrt hR]
      · intro j _ hne; simp [b, hne]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hq1_ge_p, hq1_lt⟩) hnot
    · simp only [zero_smul, Finset.sum_const_zero, add_zero, norm_neg]
      rw [Finset.sum_eq_single (posSVCount V W - 1)]
      · simp only [b, ite_eq_left rfl, norm_smul, Real.norm_eq_abs]
        have hphi_norm : ‖ellipsoidAxis V W (posSVCount V W - 1)‖ = 1 := by
          have h1 : ‖ellipsoidAxis V W (posSVCount V W - 1)‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq,
              inner_ellipsoidAxis_ellipsoidAxis V W hq1_ge_p hq1_lt hq1_ge_p hq1_lt,
              ite_eq_left rfl]
          nlinarith [norm_nonneg (ellipsoidAxis V W (posSVCount V W - 1))]
        rw [hphi_norm, mul_one, abs_of_nonneg (by positivity), mul_comm]
      · intro j _ hne; simp [b, hne]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hq1_ge_p, hq1_lt⟩) hnot

/-- Unboundedness of $\mathcal{E}_h$ when $q < \dim V$ and the residual budget is nonnegative: the
deviation set contains arbitrarily large vectors along $v_q^*$. -/
theorem ellipsoidDeviation_unbounded_of_lt_finrank {εhat : ℝ} {h : H}
    (hqn : posSVCount V W < Module.finrank ℝ V) (hR : 0 ≤ ellipsoidRadiusSq V W εhat h) (C : ℝ) :
    ∃ y ∈ ellipsoidDeviation V W εhat h, C ≤ ‖y‖ := by
  let k : Fin (Module.finrank ℝ V) := ⟨posSVCount V W, hqn⟩
  let d : Fin (Module.finrank ℝ V) → ℝ := fun j ↦ if j = k then max C 0 else 0
  refine ⟨-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
      ((0 : ℝ) * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
      d j • ((suitableRightBasis V W j : V) : H)) + 0, ?_, ?_⟩
  · refine ⟨0, d, 0, (Wᗮ ⊓ Vᗮ).zero_mem, ?_, rfl⟩
    simpa using hR
  · simp only [zero_mul, zero_smul, Finset.sum_const_zero, neg_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single k]
    · simp only [d, ite_eq_left rfl, norm_smul, Real.norm_of_nonneg (le_max_right C 0)]
      have hvk : ‖((suitableRightBasis V W k : V) : H)‖ = 1 :=
        (suitableRightBasis V W).orthonormal.1 k
      rw [hvk, mul_one]
      exact le_max_left C 0
    · intro j _ hne; simp [d, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩) hnot

/-! ### Observation Subspace Orthogonal to the Target Set -/

/-- If every element of `M` lies in `Wᗮ`, then every point estimate `ellipsoidCenter V W h`
(`h ∈ M`) vanishes identically. -/
theorem exampleWC_pointEstimates_eq_zero {M : Set H}
    (horth : ∀ h ∈ M, h ∈ Wᗮ) {h : H} (hh : h ∈ M) :
    ellipsoidCenter V W h = 0 := by
  rw [ellipsoidCenter_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 := Submodule.inner_right_of_mem_orthogonal (suitableLeftBasis V W j).2 (horth h hh)
  split_ifs <;> simp [h0]

/-- In a complete real inner product space `H`, if `M` is nonempty, every element of `M` lies in
`Wᗮ`, and `0 ≤ εhat`, then `posteriorManifold W (degenerateEllipsoid V εhat) M` equals
`ellipsoidDeviation V W εhat 0`. -/
theorem exampleWC_posteriorManifold_eq [CompleteSpace H] {M : Set H} (hM_ne : M.Nonempty)
    (horth : ∀ h ∈ M, h ∈ Wᗮ) {εhat : ℝ} (hεhat : 0 ≤ εhat) :
    posteriorManifold W (degenerateEllipsoid V εhat) M = ellipsoidDeviation V W εhat 0 := by
  have hrad_eq : ∀ {h : H}, h ∈ M →
      ellipsoidRadiusSq V W εhat h = ellipsoidRadiusSq V W εhat 0 := fun hh ↦ by
    rw [ellipsoidRadiusSq_def, ellipsoidRadiusSq_zero]
    have hsum0 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableLeftBasis V W j : W) : H), _⟫_ℝ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Submodule.inner_right_of_mem_orthogonal (suitableLeftBasis V W j).2 (horth _ hh),
          zero_pow two_ne_zero]
    rw [hsum0, sub_zero]
  ext x
  rw [posteriorManifold_eq_biUnion_inter, Set.mem_iUnion₂]
  constructor
  · rintro ⟨h, hh, hx⟩
    obtain ⟨y, ⟨b, d, z, hz, hrad, rfl⟩, rfl⟩ :=
      (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h x).mp hx
    rw [exampleWC_pointEstimates_eq_zero V W horth hh, zero_add]
    exact ⟨b, d, z, hz, (hrad_eq hh) ▸ hrad, rfl⟩
  · rintro ⟨b, d, z, hz, hrad, rfl⟩
    obtain ⟨h₀, hh₀⟩ := hM_ne
    refine ⟨h₀, hh₀, (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h₀ _).mpr ?_⟩
    rw [exampleWC_pointEstimates_eq_zero V W horth hh₀]
    exact ⟨_, ⟨b, d, z, hz, (hrad_eq hh₀).symm ▸ hrad, rfl⟩, (zero_add _).symm⟩

end EllipsoidCharacterization

end Papers.arxiv_1609_08821
