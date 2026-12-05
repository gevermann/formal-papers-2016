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
# Union-of-Ellipsoids Characterization and Theoretical Kolmogorov Width Bounds (Theorem 1)

This module formalizes Section 6, Section 7, and Appendix A.3 of Cédric Herzet, Patrick Héas,
and Angélique Drémeau, *Model Reduction from Partial Observations* (`arXiv:1609.08821v3`).

Given finite-dimensional subspaces $U \le V$ (dimensions $k$ and $n$) and an observation subspace
$W$ (dimension $m$) of a complete real Hilbert space $\mathcal{H}$, together with scalars
$\epsilon, \hat{\epsilon} \ge 0$ and the degenerate ellipsoids
$$\Sigma = \{h : \mathrm{dist}(h, U) \le \epsilon\}, \qquad
  \mathcal{M}_{\mathrm{prior}} = \{h : \mathrm{dist}(h, V) \le \hat{\epsilon}\},$$
we establish:

1. **Appendix A.3 (Equations (53)–(55))**:
   $$\mathcal{M}_{\mathrm{prior}} \cap \bigcup_{h \in \Sigma} H_h = \hat{U} + \mathcal{E},$$
   where $\hat{U} = U \sqcup \mathrm{span}\{v_j^* : q \le j < n\}$ has dimension at most
   $k^* = \min(n, k + n - q)$ (`finrank_extendedPriorSubspace_le`), and $\mathcal{E}$ is the
   explicitly parametrized ellipsoid `unionEllipsoidBody`.
2. **Upper bound $\bar{\kappa}_i$ (Equation (42), Sections 7.2.2–7.2.3)**:
   $$\bar{\kappa}_i = \begin{cases}
     \infty & i < k^*, \\
     (\epsilon + \hat{\epsilon})\,\lambda_{q - 1 - (i - k^*)}^{-1} & k^* \le i < n, \\
     \hat{\epsilon} & i \ge n,
   \end{cases}$$
   (with 0-indexed singular value index $q - 1 - (i - k^*)$, matching the paper's 1-indexed
   $\lambda_{q - (i - k^*)}$), proved via the explicit approximating subspaces $S_i = \hat{U}
   \sqcup \mathrm{span}\{\phi_j : q - (i - k^*) \le j < q\}$ (and $S_i = V$ for $i \ge n$),
   including both sub-regimes $k^* \le i < k^* + (q - p)$ (Equation (60)) and
   $k^* + (q - p) \le i < n$ (Equation (61)).
3. **Upper bound $\bar{\bar{\kappa}}_i$ (Equation (43), Section 7.2.1)**:
   $$\bar{\bar{\kappa}}_i = \begin{cases}
     \infty & (i : \mathrm{Cardinal}) < \mathrm{rank}(U) + \mathrm{rank}(W^\perp), \\
     \epsilon & \mathrm{rank}(U) + \mathrm{rank}(W^\perp) \le (i : \mathrm{Cardinal}),
   \end{cases}$$
   which automatically holds in both finite-dimensional and infinite-dimensional Hilbert spaces
   (yielding $\bar{\bar{\kappa}}_i = \infty$ for every $i \in \mathbb{N}$ when
   $\dim(\mathcal{H}) = \infty$, as remarked in Section 6).
4. **Theorem 1**: whenever $\mathcal{M} \subseteq \Sigma \cap \mathcal{M}_{\mathrm{prior}}$,
   $$\kappa_i(\mathcal{M}_{\mathrm{post}}) \le \min(\bar{\kappa}_i, \bar{\bar{\kappa}}_i)
     \quad \forall i \in \mathbb{N}.$$
5. **Extreme-regime corollaries (Section 6)**:
   - When $V \le W$: $p = q = n$, $\lambda_j = 1$ for $j < n$, $k^* = k$, and
     $\kappa_i(\mathcal{M}_{\mathrm{post}}) \le \epsilon + \hat{\epsilon}$ for $k \le i < n$
     (and $\le \hat{\epsilon}$ for $i \ge n$).
   - When $W \perp V$: $p = q = 0$, $\lambda_j = 0$, $k^* = n$, and the bound reduces to the
     prior-only width $\hat{\epsilon}$ for $i \ge n$.

## Main declarations

* `Papers.arxiv_1609_08821.extendedPriorSubspace`,
  `Papers.arxiv_1609_08821.finrank_extendedPriorSubspace_le`:
  $\hat{U}$ and $\dim(\hat{U}) \le \min(n, k + n - q)$.
* `Papers.arxiv_1609_08821.unionEllipsoidBody`,
  `Papers.arxiv_1609_08821.mem_degenerateEllipsoid_inter_biUnion_obsFiber_iff`: Appendix A.3
  characterization (Equations (53)–(55)).
* `Papers.arxiv_1609_08821.kStar`: $k^* = \min(n, k + n - q)$.
* `Papers.arxiv_1609_08821.kwUpperBound1`, `Papers.arxiv_1609_08821.kwUpperBound2`: the two
  theoretical upper bounds $\bar{\kappa}_i$ (Equation (42)) and $\bar{\bar{\kappa}}_i$
  (Equation (43)).
* `Papers.arxiv_1609_08821.ekolmogorovWidth_posterior_le_kwUpperBound1`,
  `Papers.arxiv_1609_08821.ekolmogorovWidth_posterior_le_kwUpperBound2`,
  `Papers.arxiv_1609_08821.ekolmogorovWidth_posterior_le_min`: **Theorem 1**.
* `Papers.arxiv_1609_08821.kwUpperBound1_of_le`,
  `Papers.arxiv_1609_08821.kwUpperBound1_of_isOrtho`: Section 6 extreme-regime specializations
  ($V \le W$ and $W \perp V$).

## Source correspondence

All references are to `Arxiv_JCSE.tex` (`arXiv:1609.08821v3`):
* Section 6 (Equations (40)–(43), Theorem 1): `kStar`, `kwUpperBound1`, `kwUpperBound2`,
  `ekolmogorovWidth_posterior_le_min`, `kwUpperBound1_of_le`, `kwUpperBound1_of_isOrtho`.
* Section 7 (Sections 7.1–7.2, Equations (53)–(55), (59)–(62)): `extendedPriorSubspace`,
  `unionEllipsoidBody`, `ekolmogorovWidth_posterior_le_kwUpperBound1`,
  `ekolmogorovWidth_posterior_le_kwUpperBound2`.
* Appendix A.3 (Equations (81)–(82)): `mem_degenerateEllipsoid_inter_biUnion_obsFiber_iff`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_1609_08821

/-! ### Union of Ellipsoids $\mathcal{M}_{\mathrm{prior}} \cap \bigcup_{h \in \Sigma} H_h
= \hat{U} + \mathcal{E}$ -/

section ExtendedPriorSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The extended prior subspace $\hat{U} = U \sqcup \mathrm{span}\{v_j^* : q \le j < \dim V\}$,
adjoining to `U` the vectors of the right singular basis of `V` orthogonal to `W`. -/
@[expose]
def extendedPriorSubspace (U : Submodule ℝ H) : Submodule ℝ H :=
  U ⊔ Submodule.span ℝ
    ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
      {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)})

/-- Definitional formula for `Papers.arxiv_1609_08821.extendedPriorSubspace`. -/
theorem extendedPriorSubspace_def (U : Submodule ℝ H) :
    extendedPriorSubspace V W U =
      U ⊔ Submodule.span ℝ
        ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
          {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)}) := rfl

end ExtendedPriorSubspace

section KStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ W]

/-- The threshold dimension $k^* = \min(\dim V, \dim U + (\dim V - q))$, where
$q = \mathrm{posSVCount}\, V\, W$ is the number of positive singular values between `V` and `W`. -/
@[expose]
def kStar (U : Submodule ℝ H) : ℕ :=
  min (Module.finrank ℝ V) (Module.finrank ℝ U + (Module.finrank ℝ V - posSVCount V W))

/-- Definitional formula for `Papers.arxiv_1609_08821.kStar`. -/
theorem kStar_def (U : Submodule ℝ H) :
    kStar V W U =
      min (Module.finrank ℝ V) (Module.finrank ℝ U + (Module.finrank ℝ V - posSVCount V W)) := rfl

end KStar

section UnionEllipsoidCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Dimension bound for `extendedPriorSubspace V W U`: when $U \le V$,
$\dim(\hat{U}) \le k^* = \min(\dim V, \dim U + (\dim V - q))$. -/
theorem finrank_extendedPriorSubspace_le {U : Submodule ℝ H} (hUV : U ≤ V) :
    Module.finrank ℝ (extendedPriorSubspace V W U) ≤ kStar V W U := by
  classical
  have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
    (Submodule.inclusion_injective hUV)
  set tailSpan : Submodule ℝ H :=
    Submodule.span ℝ
      ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
        {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)})
  have htail_le_V : tailSpan ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact (suitableRightBasis V W j).2
  have hUhat_le_V : extendedPriorSubspace V W U ≤ V := sup_le hUV htail_le_V
  have htail_fin : FiniteDimensional ℝ tailSpan :=
    Module.Finite.of_injective (Submodule.inclusion htail_le_V)
      (Submodule.inclusion_injective htail_le_V)
  have hle1 : Module.finrank ℝ (extendedPriorSubspace V W U) ≤ Module.finrank ℝ V :=
    Submodule.finrank_mono hUhat_le_V
  have htail_dim : Module.finrank ℝ tailSpan ≤ Module.finrank ℝ V - posSVCount V W := by
    set s : Finset (Fin (Module.finrank ℝ V)) :=
      Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ))
    have hcoe : (s : Set (Fin (Module.finrank ℝ V))) =
        {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)} := by
      ext j; simp [s]
    have hcard : s.card = Module.finrank ℝ V - posSVCount V W := by
      have hcard_lt : (Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦
          (j : ℕ) < posSVCount V W)).card = posSVCount V W := by
        have hbij :
            (Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦
                (j : ℕ) < posSVCount V W)).card = (Finset.range (posSVCount V W)).card := by
          refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact Finset.mem_range.mpr hj.2
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            have hnV : n < Module.finrank ℝ V := hn.trans_le (posSVCount_le_finrank_left V W)
            exact ⟨⟨n, hnV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (Module.finrank ℝ V))))
        (p := fun j ↦ posSVCount V W ≤ (j : ℕ))
      have hneg : Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ ¬ posSVCount V W ≤ (j : ℕ))
          = Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W) := by
        ext j; simp
      have hs_eq : Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ))
          = s := rfl
      rw [hs_eq, hneg, hcard_lt, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have himg : ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
        {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)}) =
        ((s.image (fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H))) :
          Set H) := by
      rw [Finset.coe_image, hcoe]
    have htail_le_span : tailSpan ≤
        Submodule.span ℝ ((s.image (fun j : Fin (Module.finrank ℝ V) ↦
          ((suitableRightBasis V W j : V) : H))) : Set H) := by
      dsimp only [tailSpan]; rw [himg]
    have hle_card : Module.finrank ℝ tailSpan ≤
        (s.image (fun j : Fin (Module.finrank ℝ V) ↦
          ((suitableRightBasis V W j : V) : H))).card :=
      (Submodule.finrank_mono htail_le_span).trans (finrank_span_finset_le_card _)
    exact hle_card.trans (Finset.card_image_le.trans hcard.le)
  have hle2 : Module.finrank ℝ (extendedPriorSubspace V W U) ≤
      Module.finrank ℝ U + (Module.finrank ℝ V - posSVCount V W) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U tailSpan
    have : Module.finrank ℝ ↥(U ⊔ tailSpan) ≤ Module.finrank ℝ U + Module.finrank ℝ tailSpan := by
      omega
    exact this.trans (Nat.add_le_add_left htail_dim _)
  exact le_min hle1 hle2

/-- The ellipsoid body $\mathcal{E}$ consisting of all vectors
$$\sum_{j=p}^{q-1} \lambda_j^{-1}\left(\sqrt{1 - \lambda_j^2}\, a_j - b_j\right) \phi_j
  + z + \sum_{j=0}^{m-1} a_j w_j^*$$
with $z \in W^\perp \cap V^\perp$, $\sum_{j=q}^{m-1} a_j^2 + \sum_{j=p}^{q-1} b_j^2 + \|z\|^2
\le \hat{\epsilon}^2$, and $\sum_{j=0}^{m-1} a_j^2 \le \epsilon^2$. -/
@[expose]
def unionEllipsoidBody (ε εhat : ℝ) : Set H :=
  {y : H | ∃ (a : Fin (Module.finrank ℝ W) → ℝ) (b : ℕ → ℝ) (z : H),
    z ∈ Wᗮ ⊓ Vᗮ ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
        a j ^ 2) +
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤ εhat ^ 2 ∧
    (∑ j : Fin (Module.finrank ℝ W), a j ^ 2) ≤ ε ^ 2 ∧
    y = (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
          else 0) • ellipsoidAxis V W j) +
        z +
        (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))}

/-- Definitional formula for `Papers.arxiv_1609_08821.unionEllipsoidBody`. -/
theorem unionEllipsoidBody_def (ε εhat : ℝ) :
    unionEllipsoidBody V W ε εhat =
      {y : H | ∃ (a : Fin (Module.finrank ℝ W) → ℝ) (b : ℕ → ℝ) (z : H),
        z ∈ Wᗮ ⊓ Vᗮ ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
            a j ^ 2) +
          (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤ εhat ^ 2 ∧
        (∑ j : Fin (Module.finrank ℝ W), a j ^ 2) ≤ ε ^ 2 ∧
        y = (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
              (if hjW : j < Module.finrank ℝ W then
                (crossSingularValue V W j)⁻¹ *
                  (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
              else 0) • ellipsoidAxis V W j) +
            z +
            (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))} := rfl

/-- Helper: splitting `ellipsoidCenter V W (u + ξ)` for `u ∈ V`. -/
private theorem ellipsoidCenter_add_of_mem_left {u : H} (huV : u ∈ V) (ξ : H) :
    ellipsoidCenter V W (u + ξ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
        ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H)) +
      ellipsoidCenter V W ξ := by
  have hu_inner (j : Fin (Module.finrank ℝ W)) :
      ⟪((suitableLeftBasis V W j : W) : H), u⟫_ℝ =
        if hj : (j : ℕ) < posSVCount V W then
          crossSingularValue V W j *
            ⟪((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) :
              H), u⟫_ℝ
        else 0 := by
    calc
      ⟪((suitableLeftBasis V W j : W) : H), u⟫_ℝ
          = ⟪((suitableLeftBasis V W j : W) : H), V.starProjection u⟫_ℝ := by
            rw [Submodule.starProjection_eq_self_iff.mpr huV]
      _ = ⟪V.starProjection ((suitableLeftBasis V W j : W) : H), u⟫_ℝ :=
            (Submodule.inner_starProjection_left_eq_right V _ _).symm
      _ = _ := by
            rw [starProjection_suitableLeftBasis V W j]
            by_cases hj : (j : ℕ) < posSVCount V W
            · have hjV : (j : ℕ) < Module.finrank ℝ V :=
                hj.trans_le (posSVCount_le_finrank_left V W)
              rw [dite_eq_left hjV, dite_eq_left hj, real_inner_smul_left]
            · rw [dite_eq_right hj]
              have h0 : crossSingularValue V W j = 0 :=
                (crossSingularValue_eq_zero_iff V W).mpr (Nat.le_of_not_lt hj)
              split_ifs <;> simp [h0]
  rw [ellipsoidCenter_def, ellipsoidCenter_def]
  have hstep :
      (∑ j : Fin (Module.finrank ℝ W),
        if hj : (j : ℕ) < posSVCount V W then
          (⟪((suitableLeftBasis V W j : W) : H), u + ξ⟫_ℝ * (crossSingularValue V W j)⁻¹) •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else
          ⟪((suitableLeftBasis V W j : W) : H), u + ξ⟫_ℝ • ((suitableLeftBasis V W j : W) : H)) =
      (∑ j : Fin (Module.finrank ℝ W),
        if hj : (j : ℕ) < posSVCount V W then
          ⟪((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H),
            u⟫_ℝ •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else 0) +
      (∑ j : Fin (Module.finrank ℝ W),
        if hj : (j : ℕ) < posSVCount V W then
          (⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ * (crossSingularValue V W j)⁻¹) •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else
          ⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ • ((suitableLeftBasis V W j : W) : H)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < posSVCount V W
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, inner_add_right, hu_inner j,
        dite_eq_left hj]
      have hlam_pos : 0 < crossSingularValue V W j := (crossSingularValue_pos_iff V W).mpr hj
      rw [add_mul, add_smul]
      congr 1; congr 1; field_simp [hlam_pos.ne']
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, inner_add_right, hu_inner j,
        dite_eq_right hj, zero_add, zero_add]
  rw [hstep]
  congr 1
  -- Rewrite the `dite` sum over `Fin m` as a sum over the filtered finset and apply `sum_bij`.
  have hfilt :
      (∑ j : Fin (Module.finrank ℝ W),
        if hj : (j : ℕ) < posSVCount V W then
          ⟪((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H),
            u⟫_ℝ •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else 0) =
      ∑ j ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ W) ↦ (k : ℕ) < posSVCount V W),
        if hj : (j : ℕ) < posSVCount V W then
          ⟪((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H),
            u⟫_ℝ •
            ((suitableRightBasis V W ⟨j, hj.trans_le (posSVCount_le_finrank_left V W)⟩ : V) : H)
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hnot : ¬ (j : ℕ) < posSVCount V W := fun hlt ↦ hj ⟨Finset.mem_univ j, hlt⟩
    rw [dite_eq_right hnot]
  rw [hfilt]
  refine Finset.sum_bij (fun (j : Fin (Module.finrank ℝ W))
      (hj : j ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℝ W) ↦
        (k : ℕ) < posSVCount V W)) ↦
      (⟨j, (Finset.mem_filter.mp hj).2.trans_le (posSVCount_le_finrank_left V W)⟩ :
        Fin (Module.finrank ℝ V))) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
  · intro j1 _ j2 _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hkW : (k : ℕ) < Module.finrank ℝ W := hk.2.trans_le (posSVCount_le_finrank_right V W)
    exact ⟨⟨k, hkW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, Fin.ext rfl⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [dite_eq_left hj.2]

private theorem sum_suitableRightBasis_lt_add_ge {u : H} (huV : u ∈ V) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
      ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H)) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
      ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ •
        ((suitableRightBasis V W j : V) : H)) = u := by
  have hu_repr :
      u = ∑ j : Fin (Module.finrank ℝ V),
        ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H) := by
    have hsum := (suitableRightBasis V W).sum_repr' ⟨u, huV⟩
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum.symm
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (Module.finrank ℝ V))))
    (p := fun j ↦ (j : ℕ) < posSVCount V W)
    (f := fun j ↦ ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ •
      ((suitableRightBasis V W j : V) : H))
  have hnot :
      Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ ¬ (j : ℕ) < posSVCount V W) =
        Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)) := by
    ext j; simp
  rw [hnot] at hpart
  exact hpart.trans hu_repr.symm

private theorem center_add_deviation_eq_uhat_add_body {u : H} (huV : u ∈ V) (ξ : H)
    (b : ℕ → ℝ) (d : Fin (Module.finrank ℝ V) → ℝ) (z : H) :
    ellipsoidCenter V W (u + ξ) +
      (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
       (∑ j ∈ Finset.univ.filter
          (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          d j • ((suitableRightBasis V W j : V) : H)) + z) =
    (u + ∑ j ∈ Finset.univ.filter
        (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        (d j - ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ) •
          ((suitableRightBasis V W j : V) : H)) +
    ((∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (if hjW : j < Module.finrank ℝ W then
          (crossSingularValue V W j)⁻¹ *
            (Real.sqrt (1 - crossSingularValue V W j ^ 2) *
              ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), ξ⟫_ℝ - b j)
        else 0) • ellipsoidAxis V W j) +
      z +
      (∑ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ • ((suitableLeftBasis V W j : W) : H))) := by
  have hu_part := sum_suitableRightBasis_lt_add_ge V W huV
  have hu_split :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
        ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        d j • ((suitableRightBasis V W j : V) : H)) =
      u + ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        (d j - ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ) •
          ((suitableRightBasis V W j : V) : H) := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib]
    have h_abel {x y w u' : H} (h : x + y = u') : x + w = u' + (w - y) := by subst h; abel
    exact h_abel hu_part
  have hxi_eq := center_add_deviation_eq_four_way V W ξ b 0 z
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hxi_eq
  have hy_eq :
      ellipsoidCenter V W ξ +
        (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) + z) =
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        (if hjW : j < Module.finrank ℝ W then
          (crossSingularValue V W j)⁻¹ *
            (Real.sqrt (1 - crossSingularValue V W j ^ 2) *
              ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), ξ⟫_ℝ - b j)
        else 0) • ellipsoidAxis V W j) +
      z +
      (∑ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ • ((suitableLeftBasis V W j : W) : H)) := by
    rw [hxi_eq]
    have hsum_eq :
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), ξ⟫_ℝ *
                Real.sqrt (1 - crossSingularValue V W j ^ 2) - b j)
          else 0) • ellipsoidAxis V W j) =
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (Real.sqrt (1 - crossSingularValue V W j ^ 2) *
                ⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), ξ⟫_ℝ - b j)
          else 0) • ellipsoidAxis V W j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · congr 1; ring
      · rfl
    rw [hsum_eq]; abel
  calc
    ellipsoidCenter V W (u + ξ) +
        (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
         (∑ j ∈ Finset.univ.filter
            (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
            d j • ((suitableRightBasis V W j : V) : H)) + z)
        = ((∑ j ∈ Finset.univ.filter
              (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
              ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ •
                ((suitableRightBasis V W j : V) : H)) +
           (∑ j ∈ Finset.univ.filter
              (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
              d j • ((suitableRightBasis V W j : V) : H))) +
          (ellipsoidCenter V W ξ +
            (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
                (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) + z)) := by
          rw [ellipsoidCenter_add_of_mem_left V W huV ξ]; abel
    _ = _ := by rw [hu_split, hy_eq]

private theorem mem_extendedPrior_add_unionEllipsoidBody_of_mem_inter [CompleteSpace H]
    {U : Submodule ℝ H} (hUV : U ≤ V) {ε εhat : ℝ} (hεhat : 0 ≤ εhat) {h' : H}
    (hh' : h' ∈ degenerateEllipsoid V εhat ∩ (⋃ h ∈ degenerateEllipsoid U ε, obsFiber W h)) :
    ∃ uhat ∈ extendedPriorSubspace V W U, ∃ y ∈ unionEllipsoidBody V W ε εhat, h' = uhat + y := by
  have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
    (Submodule.inclusion_injective hUV)
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  rcases hh' with ⟨hmemV, hmemUnion⟩
  obtain ⟨h, hh, hh'obs⟩ := Set.mem_iUnion₂.mp hmemUnion
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h h').mp
    ⟨hmemV, hh'obs⟩
  rcases hy₀ with ⟨b, d, z, hz, hrad, rfl⟩
  obtain ⟨u, hu, ξ, hξ, rfl⟩ := (mem_degenerateEllipsoid_iff_exists_add_closedBall U ε h).mp hh
  have huV : u ∈ V := hUV hu
  let a : Fin (Module.finrank ℝ W) → ℝ := fun j ↦ ⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ
  have ha_sq : ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 ≤ ε ^ 2 := by
    have hPW_norm : ‖W.starProjection ξ‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 := by
      have hrepr := (suitableLeftBasis V W).repr.norm_map (W.orthogonalProjectionOnto ξ)
      have hnorm_eq : ‖W.starProjection ξ‖ = ‖(suitableLeftBasis V W).repr
          (W.orthogonalProjectionOnto ξ)‖ := by
        simp
      rw [hnorm_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply]
      change ⟪((suitableLeftBasis V W j : W) : H), W.starProjection ξ⟫_ℝ ^ 2 = a j ^ 2
      rw [← Submodule.inner_starProjection_left_eq_right W,
        Submodule.starProjection_eq_self_iff.mpr (suitableLeftBasis V W j).2]
    have hξnorm : ‖ξ‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hle : ‖W.starProjection ξ‖ ≤ ε := (W.norm_starProjection_apply_le ξ).trans hξnorm
    rw [← hPW_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  let uhat : H := u +
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
      (d j - ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ) •
        ((suitableRightBasis V W j : V) : H)
  have huhat_mem : uhat ∈ extendedPriorSubspace V W U := by
    refine Submodule.add_mem_sup hu ?_
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj.2, rfl⟩)
  let y : H :=
    (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
      (if hjW : j < Module.finrank ℝ W then
        (crossSingularValue V W j)⁻¹ *
          (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
      else 0) • ellipsoidAxis V W j) +
    z +
    (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))
  have hy_mem : y ∈ unionEllipsoidBody V W ε εhat := by
    refine ⟨a, b, z, hz, ?_, ha_sq, rfl⟩
    rw [ellipsoidRadiusSq_def] at hrad
    have htail_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableLeftBasis V W j : W) : H), u + ξ⟫_ℝ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          a j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hu0 : ⟪((suitableLeftBasis V W j : W) : H), u⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal huV
          (suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W hj.2)
      rw [inner_add_right, hu0, zero_add]
    linarith
  exact ⟨uhat, huhat_mem, y, hy_mem, center_add_deviation_eq_uhat_add_body V W huV ξ b d z⟩

private theorem eq_sum_suitableRightBasis_of_mem_tailSpan {vtail : H}
    (hvtail : vtail ∈ Submodule.span ℝ
      ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
        {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)})) :
    vtail = ∑ j ∈ Finset.univ.filter
        (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
        ⟪((suitableRightBasis V W j : V) : H), vtail⟫_ℝ •
          ((suitableRightBasis V W j : V) : H) := by
  have hvtail_le :
      Submodule.span ℝ
          ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
            {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)}) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact (suitableRightBasis V W j).2
  have hvtailV : vtail ∈ V := hvtail_le hvtail
  have hfull :
      vtail = ∑ j : Fin (Module.finrank ℝ V),
        ⟪((suitableRightBasis V W j : V) : H), vtail⟫_ℝ •
          ((suitableRightBasis V W j : V) : H) := by
    have hsum := (suitableRightBasis V W).sum_repr' ⟨vtail, hvtailV⟩
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum.symm
  rw [Finset.sum_filter]
  conv_lhs => rw [hfull]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : posSVCount V W ≤ (j : ℕ)
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    have horth : vtail ∈ (Submodule.span ℝ {((suitableRightBasis V W j : V) : H)})ᗮ := by
      have hle :
          Submodule.span ℝ
              ((fun k : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W k : V) : H)) ''
                {k : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (k : ℕ)}) ≤
            (Submodule.span ℝ {((suitableRightBasis V W j : V) : H)})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        change ((suitableRightBasis V W k : V) : H) ∈
          (Submodule.span ℝ {((suitableRightBasis V W j : V) : H)})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hne : j ≠ k := fun heq ↦ hj (heq ▸ hk)
        exact (orthonormal_iff_ite.mp (suitableRightBasis V W).orthonormal j k).trans
          (ite_eq_right hne)
      exact hle hvtail
    have h0 : ⟪((suitableRightBasis V W j : V) : H), vtail⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp horth
    rw [h0, zero_smul]

private theorem inner_suitableLeftBasis_sum (a : Fin (Module.finrank ℝ W) → ℝ)
    (j : Fin (Module.finrank ℝ W)) :
    ⟪((suitableLeftBasis V W j : W) : H),
      ∑ k : Fin (Module.finrank ℝ W), a k • ((suitableLeftBasis V W k : W) : H)⟫_ℝ = a j := by
  rw [inner_sum, Finset.sum_eq_single j]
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

private theorem uhat_add_body_eq_center_add_deviation {u vtail : H} (huV : u ∈ V)
    (hvtail : vtail ∈ Submodule.span ℝ
      ((fun j : Fin (Module.finrank ℝ V) ↦ ((suitableRightBasis V W j : V) : H)) ''
        {j : Fin (Module.finrank ℝ V) | posSVCount V W ≤ (j : ℕ)}))
    (a : Fin (Module.finrank ℝ W) → ℝ) (b : ℕ → ℝ) (z : H) :
    let ξ : H := ∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)
    let d : Fin (Module.finrank ℝ V) → ℝ := fun j ↦
      ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ +
        ⟪((suitableRightBasis V W j : V) : H), vtail⟫_ℝ
    u + vtail +
      ((∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
          else 0) • ellipsoidAxis V W j) + z + ξ) =
    ellipsoidCenter V W (u + ξ) +
      (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) +
       (∑ j ∈ Finset.univ.filter
          (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          d j • ((suitableRightBasis V W j : V) : H)) + z) := by
  intro ξ d
  have hcenter_u : ellipsoidCenter V W (u + ξ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
        ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H)) +
      ellipsoidCenter V W ξ := ellipsoidCenter_add_of_mem_left V W huV ξ
  have hxi_eq := center_add_deviation_eq_four_way V W ξ b 0 z
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hxi_eq
  have hxi_sub :
      ellipsoidCenter V W ξ +
        (-(∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (b j * (crossSingularValue V W j)⁻¹) • ellipsoidAxis V W j) + z) =
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
          else 0) • ellipsoidAxis V W j) + z + ξ := by
    rw [hxi_eq]
    have h1 : (∑ j : Fin (Module.finrank ℝ W),
        ⟪((suitableLeftBasis V W j : W) : H), ξ⟫_ℝ •
          ((suitableLeftBasis V W j : W) : H)) = ξ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inner_suitableLeftBasis_sum V W a j]
    have h2 :
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (⟪((suitableLeftBasis V W ⟨j, hjW⟩ : W) : H), ξ⟫_ℝ *
                Real.sqrt (1 - crossSingularValue V W j ^ 2) - b j)
          else 0) • ellipsoidAxis V W j) =
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
          (if hjW : j < Module.finrank ℝ W then
            (crossSingularValue V W j)⁻¹ *
              (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
          else 0) • ellipsoidAxis V W j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjW
      · rw [inner_suitableLeftBasis_sum V W a ⟨j, hjW⟩]; congr 1; ring
      · rfl
    rw [h1, h2]; abel
  have hu_part :
      u + vtail =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ (j : ℕ) < posSVCount V W),
          ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ • ((suitableRightBasis V W j : V) : H)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ V) ↦ posSVCount V W ≤ (j : ℕ)),
          d j • ((suitableRightBasis V W j : V) : H)) := by
    have hpart' := sum_suitableRightBasis_lt_add_ge V W huV
    have hvtail_repr := eq_sum_suitableRightBasis_of_mem_tailSpan V W hvtail
    dsimp only [d]
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib, ← hvtail_repr, ← add_assoc, hpart']
  rw [hcenter_u, hu_part, ← hxi_sub]
  abel

private theorem mem_inter_of_mem_extendedPrior_add_unionEllipsoidBody [CompleteSpace H]
    {U : Submodule ℝ H} (hUV : U ≤ V) {ε εhat : ℝ} (hε : 0 ≤ ε) (hεhat : 0 ≤ εhat) {h' : H}
    (hh' : ∃ uhat ∈ extendedPriorSubspace V W U, ∃ y ∈ unionEllipsoidBody V W ε εhat,
      h' = uhat + y) :
    h' ∈ degenerateEllipsoid V εhat ∩ (⋃ h ∈ degenerateEllipsoid U ε, obsFiber W h) := by
  have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
    (Submodule.inclusion_injective hUV)
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace U
  rcases hh' with ⟨uhat, huhat, y, ⟨a, b, z, hz, hrad, ha_sq, rfl⟩, rfl⟩
  rcases Submodule.mem_sup.mp huhat with ⟨u, hu, vtail, hvtail, rfl⟩
  have huV : u ∈ V := hUV hu
  let ξ : H := ∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)
  have hξ_norm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 := by
    have hcomb := norm_sq_four_way_combination V W a 0 0 (Wᗮ ⊓ Vᗮ).zero_mem 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, norm_zero,
      zero_pow two_ne_zero] at hcomb
    exact hcomb
  have hξ_mem : ξ ∈ Metric.closedBall (0 : H) ε := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε two_ne_zero).mp (hξ_norm_sq.symm ▸ ha_sq)
  let h : H := u + ξ
  have hh_mem : h ∈ degenerateEllipsoid U ε :=
    (mem_degenerateEllipsoid_iff_exists_add_closedBall U ε h).mpr ⟨u, hu, ξ, hξ_mem, rfl⟩
  let d : Fin (Module.finrank ℝ V) → ℝ := fun j ↦
    ⟪((suitableRightBasis V W j : V) : H), u⟫_ℝ +
      ⟪((suitableRightBasis V W j : V) : H), vtail⟫_ℝ
  have hmem_inter :
      u + vtail +
        ((∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
            (if hjW : j < Module.finrank ℝ W then
              (crossSingularValue V W j)⁻¹ *
                (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
            else 0) • ellipsoidAxis V W j) + z + ξ) ∈
      degenerateEllipsoid V εhat ∩ obsFiber W h := by
    rw [uhat_add_body_eq_center_add_deviation V W huV hvtail a b z]
    refine (mem_degenerateEllipsoid_inter_obsFiber_iff V W hεhat h _).mpr ⟨_, ?_, rfl⟩
    refine ⟨b, d, z, hz, ?_, rfl⟩
    rw [ellipsoidRadiusSq_def]
    have htail_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          ⟪((suitableLeftBasis V W j : W) : H), h⟫_ℝ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)),
          a j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hu0 : ⟪((suitableLeftBasis V W j : W) : H), u⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal huV
          (suitableLeftBasis_mem_orthogonal_of_posSVCount_le V W hj.2)
      dsimp only [h]
      rw [inner_add_right, hu0, zero_add, inner_suitableLeftBasis_sum V W a j]
    linarith
  exact ⟨hmem_inter.1, Set.mem_biUnion hh_mem hmem_inter.2⟩

/-- Minkowski-sum characterization of the intersection of the prior degenerate ellipsoid with the
union of observation fibers over $\Sigma = \{h : \mathrm{dist}(h, U) \le \epsilon\}$: for
$U \le V$, $\epsilon \ge 0$, and $\hat{\epsilon} \ge 0$,
$$\mathcal{M}_{\mathrm{prior}} \cap \bigcup_{h \in \Sigma} H_h = \hat{U} + \mathcal{E}.$$ -/
theorem mem_degenerateEllipsoid_inter_biUnion_obsFiber_iff [CompleteSpace H]
    {U : Submodule ℝ H} (hUV : U ≤ V) {ε εhat : ℝ} (hε : 0 ≤ ε) (hεhat : 0 ≤ εhat) (h' : H) :
    h' ∈ degenerateEllipsoid V εhat ∩ (⋃ h ∈ degenerateEllipsoid U ε, obsFiber W h) ↔
      ∃ uhat ∈ extendedPriorSubspace V W U, ∃ y ∈ unionEllipsoidBody V W ε εhat, h' = uhat + y := by
  constructor
  · exact mem_extendedPrior_add_unionEllipsoidBody_of_mem_inter V W hUV hεhat
  · exact mem_inter_of_mem_extendedPrior_add_unionEllipsoidBody V W hUV hε hεhat

end UnionEllipsoidCharacterization

/-! ### Theoretical Upper Bounds on $\kappa_i(\mathcal{M}_{\mathrm{post}})$ -/

section KwUpperBound1Def

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The first theoretical upper bound $\bar{\kappa}_i$ on the Kolmogorov $i$-width of the posterior
manifold:
* $\infty$ if $i < k^*$,
* $(\epsilon + \hat{\epsilon})\,\lambda_{q - 1 - (i - k^*)}^{-1}$ if $k^* \le i < \dim V$
  (with 0-indexed singular value index $q - 1 - (i - k^*)$),
* $\hat{\epsilon}$ if $i \ge \dim V$. -/
@[expose]
def kwUpperBound1 (U : Submodule ℝ H) (ε εhat : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if i < kStar V W U then ⊤
  else if i < Module.finrank ℝ V then
    ENNReal.ofReal ((ε + εhat) *
      (crossSingularValue V W (posSVCount V W - 1 - (i - kStar V W U)))⁻¹)
  else ENNReal.ofReal εhat

/-- Definitional formula for `Papers.arxiv_1609_08821.kwUpperBound1`. -/
theorem kwUpperBound1_def (U : Submodule ℝ H) (ε εhat : ℝ) (i : ℕ) :
    kwUpperBound1 V W U ε εhat i =
      if i < kStar V W U then ⊤
      else if i < Module.finrank ℝ V then
        ENNReal.ofReal ((ε + εhat) *
          (crossSingularValue V W (posSVCount V W - 1 - (i - kStar V W U)))⁻¹)
      else ENNReal.ofReal εhat := rfl

end KwUpperBound1Def

section KwUpperBound2Def

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W U : Submodule ℝ H)

/-- The second theoretical upper bound $\bar{\bar{\kappa}}_i$ on the Kolmogorov $i$-width of the
posterior manifold:
* $\infty$ if $(i : \mathrm{Cardinal}) < \mathrm{rank}(U) + \mathrm{rank}(W^\perp)$,
* $\epsilon$ if $\mathrm{rank}(U) + \mathrm{rank}(W^\perp) \le (i : \mathrm{Cardinal})$.
In particular, when $\dim(\mathcal{H}) = \infty$ and `W` is finite-dimensional,
$\mathrm{rank}(W^\perp) \ge \aleph_0$, so $\bar{\bar{\kappa}}_i = \infty$ for every
$i \in \mathbb{N}$. -/
@[expose]
def kwUpperBound2 (ε : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if (i : Cardinal) < Module.rank ℝ U + Module.rank ℝ (Wᗮ : Submodule ℝ H) then ⊤
  else ENNReal.ofReal ε

/-- Definitional formula for `Papers.arxiv_1609_08821.kwUpperBound2`. -/
theorem kwUpperBound2_def (ε : ℝ) (i : ℕ) :
    kwUpperBound2 W U ε i =
      if (i : Cardinal) < Module.rank ℝ U + Module.rank ℝ (Wᗮ : Submodule ℝ H) then ⊤
      else ENNReal.ofReal ε := rfl

end KwUpperBound2Def

section KwUpperBound2Proof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ W]

/-- Upper bound $\kappa_i(\mathcal{M}_{\mathrm{post}}) \le \bar{\bar{\kappa}}_i$ obtained by
approximating the posterior manifold in the subspace $U \sqcup W^\perp$. -/
theorem ekolmogorovWidth_posterior_le_kwUpperBound2
    {U : Submodule ℝ H} {M : Set H} {ε εhat : ℝ} (hε : 0 ≤ ε)
    (hM : M ⊆ degenerateEllipsoid U ε ∩ degenerateEllipsoid V εhat) (i : ℕ) :
    ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V εhat) M) i ≤
      kwUpperBound2 W U ε i := by
  rw [kwUpperBound2_def]
  split_ifs with hlt
  · exact le_top
  · push Not at hlt
    let S : Submodule ℝ H := U ⊔ Wᗮ
    have hSrank : Module.rank ℝ S ≤ i := by
      have hsup : Module.rank ℝ S ≤ Module.rank ℝ U + Module.rank ℝ (Wᗮ : Submodule ℝ H) := by
        have h := Submodule.rank_sup_add_rank_inf_eq U Wᗮ
        exact (le_self_add).trans h.le
      exact hsup.trans hlt
    refine ekolmogorovWidth_le_ofReal_of_forall_infDist_le hSrank hε fun x hx ↦ ?_
    rw [mem_posteriorManifold_iff] at hx
    rcases hx with ⟨-, h, hhM, hproj⟩
    have hhU : h ∈ degenerateEllipsoid U ε := (hM hhM).1
    obtain ⟨w, hwWp, rfl⟩ := (mem_obsFiber_iff_exists_orthogonal W h x).mp hproj
    have hdist_le : Metric.infDist (h + w) (S : Set H) ≤ Metric.infDist h (U : Set H) := by
      rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
      have : Nonempty U := ⟨⟨0, U.zero_mem⟩⟩
      have : Nonempty S := ⟨⟨0, S.zero_mem⟩⟩
      refine le_ciInf fun u ↦ ?_
      have huw : (u : H) + w ∈ S := Submodule.add_mem_sup u.2 hwWp
      have hbdd : BddBelow (Set.range fun y : S ↦ dist (h + w) (y : H)) :=
        ⟨(0 : ℝ), by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩
      have h1 : ⨅ y : S, dist (h + w) (y : H) ≤ dist (h + w) ((⟨(u : H) + w, huw⟩ : S) : H) :=
        ciInf_le hbdd ⟨(u : H) + w, huw⟩
      simpa [dist_eq_norm, add_sub_add_right_eq_sub] using h1
    exact hdist_le.trans hhU

end KwUpperBound2Proof

private theorem inv_sq_mul_add_norm_sq_le
    {lam0 ε εhat B Z : ℝ} (hlam0_pos : 0 < lam0) (hlam0_le_one : lam0 ≤ 1)
    (hε : 0 ≤ ε) (hB_nonneg : 0 ≤ B) (hBZ_sq : B ^ 2 + Z ≤ εhat ^ 2) (hB_le : B ≤ εhat)
    (hZ_nonneg : 0 ≤ Z) :
    lam0⁻¹ ^ 2 * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 + Z + ε ^ 2 ≤
      ((ε + εhat) * lam0⁻¹) ^ 2 := by
  have h1_lam0_nonneg : 0 ≤ 1 - lam0 ^ 2 := by nlinarith
  have hsqrt_le_one : Real.sqrt (1 - lam0 ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
  have hclear :
      lam0 ^ 2 * (lam0⁻¹ ^ 2 * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 + Z + ε ^ 2) ≤
        lam0 ^ 2 * ((ε + εhat) * lam0⁻¹) ^ 2 := by
    have hinv : lam0 ^ 2 * lam0⁻¹ ^ 2 = 1 := by field_simp [hlam0_pos.ne']
    have hL :
        lam0 ^ 2 * (lam0⁻¹ ^ 2 * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 + Z + ε ^ 2) =
          (1 - lam0 ^ 2) * ε ^ 2 + B ^ 2 + 2 * Real.sqrt (1 - lam0 ^ 2) * ε * B +
            lam0 ^ 2 * Z + lam0 ^ 2 * ε ^ 2 := by
      have hsq := Real.sq_sqrt h1_lam0_nonneg
      calc
        lam0 ^ 2 * (lam0⁻¹ ^ 2 * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 + Z + ε ^ 2)
            = (lam0 ^ 2 * lam0⁻¹ ^ 2) * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 +
                lam0 ^ 2 * Z + lam0 ^ 2 * ε ^ 2 := by ring
        _ = (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 + lam0 ^ 2 * Z + lam0 ^ 2 * ε ^ 2 := by
              rw [hinv, one_mul]
        _ = Real.sqrt (1 - lam0 ^ 2) ^ 2 * ε ^ 2 + B ^ 2 +
              2 * Real.sqrt (1 - lam0 ^ 2) * ε * B + lam0 ^ 2 * Z + lam0 ^ 2 * ε ^ 2 := by
              ring
        _ = _ := by rw [hsq]
    have hR : lam0 ^ 2 * ((ε + εhat) * lam0⁻¹) ^ 2 = (ε + εhat) ^ 2 := by
      field_simp [hlam0_pos.ne']
    rw [hL, hR]
    have hz_term : lam0 ^ 2 * Z ≤ Z := by nlinarith
    have hcross : Real.sqrt (1 - lam0 ^ 2) * ε * B ≤ ε * εhat := by
      have hle1 : Real.sqrt (1 - lam0 ^ 2) * ε ≤ ε := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hsqrt_le_one hε
      exact mul_le_mul hle1 hB_le hB_nonneg hε
    nlinarith
  exact le_of_mul_le_mul_left hclear (sq_pos_of_pos hlam0_pos)

section MainTheoremAndRegimes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

private theorem sum_sqrt_one_sub_crossSingularValue_sq_mul_sq_le
    {r : ℕ} (hr_le_q : r ≤ posSVCount V W) {ε : ℝ} {a : Fin (Module.finrank ℝ W) → ℝ}
    (ha_sq : ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 ≤ ε ^ 2) :
    ∑ j ∈ Finset.Ico (unitSVCount V W) r,
      (if hjW : j < Module.finrank ℝ W then
        Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩
      else 0) ^ 2 ≤
      (1 - crossSingularValue V W (r - 1) ^ 2) * ε ^ 2 := by
  set lam0 := crossSingularValue V W (r - 1)
  have hlam0_nonneg : 0 ≤ lam0 := crossSingularValue_nonneg V W (r - 1)
  have hlam0_le_one : lam0 ≤ 1 := crossSingularValue_le_one V W (r - 1)
  have h1_lam0_nonneg : 0 ≤ 1 - lam0 ^ 2 := by nlinarith
  have hsum_a :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r,
        (if hjW : j < Module.finrank ℝ W then a ⟨j, hjW⟩ ^ 2 else 0) ≤
      ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 := by
    have hbij :
        ∑ j ∈ Finset.Ico (unitSVCount V W) r,
          (if hjW : j < Module.finrank ℝ W then a ⟨j, hjW⟩ ^ 2 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) ↦
            unitSVCount V W ≤ (j : ℕ) ∧ (j : ℕ) < r), a j ^ 2 := by
      refine Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.Ico (unitSVCount V W) r) ↦
          (⟨j, ((Finset.mem_Ico.mp hj).2.trans_le hr_le_q).trans_le
            (posSVCount_le_finrank_right V W)⟩ : Fin (Module.finrank ℝ W))) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      · intro j1 _ j2 _ heq; exact congrArg Fin.val heq
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact ⟨k.1, Finset.mem_Ico.mpr hk.2, Fin.ext rfl⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hjW : j < Module.finrank ℝ W :=
          (hj.2.trans_le hr_le_q).trans_le (posSVCount_le_finrank_right V W)
        rw [dite_eq_left hjW]
    rw [hbij]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hterm :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r,
        (if hjW : j < Module.finrank ℝ W then
          Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩
        else 0) ^ 2 ≤
        (1 - lam0 ^ 2) *
          ∑ j ∈ Finset.Ico (unitSVCount V W) r,
            (if hjW : j < Module.finrank ℝ W then a ⟨j, hjW⟩ ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj_lt_q : j < posSVCount V W := by omega
    have hjW : j < Module.finrank ℝ W := hj_lt_q.trans_le (posSVCount_le_finrank_right V W)
    have hlam_le : lam0 ≤ crossSingularValue V W j := crossSingularValue_antitone V W (by omega)
    have hlam_j_nonneg : 0 ≤ crossSingularValue V W j := crossSingularValue_nonneg V W j
    have h1j_nonneg : 0 ≤ 1 - crossSingularValue V W j ^ 2 :=
      (one_sub_crossSingularValue_sq_pos V W hj.1).le
    have h1j_le : 1 - crossSingularValue V W j ^ 2 ≤ 1 - lam0 ^ 2 := by nlinarith
    rw [dite_eq_left hjW, dite_eq_left hjW, mul_pow, Real.sq_sqrt h1j_nonneg]
    exact mul_le_mul_of_nonneg_right h1j_le (sq_nonneg _)
  exact hterm.trans (mul_le_mul_of_nonneg_left (hsum_a.trans ha_sq) h1_lam0_nonneg)

/-- Elementary quadratic Cauchy–Schwarz bound on the ellipsoid tail norm:
for $p < r \le q$ and `idx = r - 1`, if $\sum_{j=0}^{m-1} a_j^2 \le \epsilon^2$ and
$\sum_{j=p}^{q-1} b_j^2 + \|z\|^2 \le \hat{\epsilon}^2$, then
$$\sum_{j=p}^{r-1} \lambda_j^{-2}(\sqrt{1 - \lambda_j^2}\, a_j - b_j)^2 + \|z\|^2 +
  \sum_{j=0}^{m-1} a_j^2 \le \left((\epsilon + \hat{\epsilon}) \lambda_{r-1}^{-1}\right)^2.$$ -/
private theorem ellipsoid_tail_norm_sq_le
    {r : ℕ} (hp_lt_r : unitSVCount V W < r) (hr_le_q : r ≤ posSVCount V W)
    {ε εhat : ℝ} (hε : 0 ≤ ε) (hεhat : 0 ≤ εhat)
    {a : Fin (Module.finrank ℝ W) → ℝ} {b : ℕ → ℝ} {z : H}
    (ha_sq : ∑ j : Fin (Module.finrank ℝ W), a j ^ 2 ≤ ε ^ 2)
    (hbz_sq : (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤ εhat ^ 2) :
    let idx := r - 1
    let c : ℕ → ℝ := fun j ↦
      if hjW : j < Module.finrank ℝ W then
        (crossSingularValue V W j)⁻¹ *
          (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
      else 0
    (∑ j ∈ Finset.Ico (unitSVCount V W) r, c j ^ 2) + ‖z‖ ^ 2 +
        (∑ j : Fin (Module.finrank ℝ W), a j ^ 2) ≤
      ((ε + εhat) * (crossSingularValue V W idx)⁻¹) ^ 2 := by
  intro idx c
  have hidx_lt_q : idx < posSVCount V W := by omega
  set lam0 := crossSingularValue V W idx
  have hlam0_pos : 0 < lam0 := (crossSingularValue_pos_iff V W).mpr hidx_lt_q
  have hlam0_le_one : lam0 ≤ 1 := crossSingularValue_le_one V W idx
  have h1_lam0_nonneg : 0 ≤ 1 - lam0 ^ 2 := by nlinarith
  set B : ℝ := Real.sqrt (∑ j ∈ Finset.Ico (unitSVCount V W) r, b j ^ 2)
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = ∑ j ∈ Finset.Ico (unitSVCount V W) r, b j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBZ_sq : B ^ 2 + ‖z‖ ^ 2 ≤ εhat ^ 2 := by
    have hsub : Finset.Ico (unitSVCount V W) r ⊆ Finset.Ico (unitSVCount V W) (posSVCount V W) :=
      Finset.Ico_subset_Ico_right hr_le_q
    have h1 : ∑ j ∈ Finset.Ico (unitSVCount V W) r, b j ^ 2 ≤
        ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    linarith
  have hB_le : B ≤ εhat :=
    (pow_le_pow_iff_left₀ hB_nonneg hεhat two_ne_zero).mp (by nlinarith [sq_nonneg ‖z‖])
  let uvec : ℕ → ℝ := fun j ↦
    if hjW : j < Module.finrank ℝ W then
      Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩
    else 0
  have h1 :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r, c j ^ 2 ≤
        lam0⁻¹ ^ 2 * ∑ j ∈ Finset.Ico (unitSVCount V W) r, (uvec j - b j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj_lt_q : j < posSVCount V W := by omega
    have hjW : j < Module.finrank ℝ W := hj_lt_q.trans_le (posSVCount_le_finrank_right V W)
    have hlam_j_pos : 0 < crossSingularValue V W j := (crossSingularValue_pos_iff V W).mpr hj_lt_q
    have hlam_le : lam0 ≤ crossSingularValue V W j :=
      crossSingularValue_antitone V W (by omega)
    have hinv_le : (crossSingularValue V W j)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos hlam_le
    dsimp only [c, uvec]
    rw [dite_eq_left hjW, dite_eq_left hjW, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hlam_j_pos.le) hinv_le 2) (sq_nonneg _)
  have hu_sq : ∑ j ∈ Finset.Ico (unitSVCount V W) r, uvec j ^ 2 ≤ (1 - lam0 ^ 2) * ε ^ 2 :=
    sum_sqrt_one_sub_crossSingularValue_sq_mul_sq_le V W hr_le_q ha_sq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.Ico (unitSVCount V W) r) (fun j ↦ |uvec j|) (fun j ↦ |b j|)
  simp only [sq_abs] at hcs
  have hprod_le :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r, |uvec j| * |b j| ≤
        Real.sqrt (1 - lam0 ^ 2) * ε * B := by
    have hsq_prod :
        (∑ j ∈ Finset.Ico (unitSVCount V W) r, |uvec j| * |b j|) ^ 2 ≤
          (Real.sqrt (1 - lam0 ^ 2) * ε * B) ^ 2 := by
      have hmul := hcs.trans (mul_le_mul hu_sq hB_sq.symm.le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have hrhs : (1 - lam0 ^ 2) * ε ^ 2 * B ^ 2 = (Real.sqrt (1 - lam0 ^ 2) * ε * B) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h1_lam0_nonneg]
      linarith
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity) two_ne_zero).mp hsq_prod
  have h2 :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r, (uvec j - b j) ^ 2 ≤
        (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 := by
    have hexpand :
        ∑ j ∈ Finset.Ico (unitSVCount V W) r, (uvec j - b j) ^ 2 ≤
          (∑ j ∈ Finset.Ico (unitSVCount V W) r, uvec j ^ 2) +
          (∑ j ∈ Finset.Ico (unitSVCount V W) r, b j ^ 2) +
          2 * ∑ j ∈ Finset.Ico (unitSVCount V W) r, |uvec j| * |b j| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : -(uvec j * b j) ≤ |uvec j| * |b j| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith
    have hrhs_exp :
        (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 =
          (1 - lam0 ^ 2) * ε ^ 2 + B ^ 2 + 2 * (Real.sqrt (1 - lam0 ^ 2) * ε * B) := by
      ring_nf; rw [Real.sq_sqrt h1_lam0_nonneg]; ring
    linarith
  have hc_sum_B :
      ∑ j ∈ Finset.Ico (unitSVCount V W) r, c j ^ 2 ≤
        lam0⁻¹ ^ 2 * (Real.sqrt (1 - lam0 ^ 2) * ε + B) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hcombine :=
    inv_sq_mul_add_norm_sq_le hlam0_pos hlam0_le_one hε hB_nonneg hBZ_sq hB_le (sq_nonneg ‖z‖)
  linarith

private theorem rank_extendedPrior_sup_tailAxes_le [DecidableEq H] {U : Submodule ℝ H}
    (hUV : U ≤ V) {i cut : ℕ} (hi : kStar V W U ≤ i)
    (hcut : posSVCount V W - (i - kStar V W U) ≤ cut) :
    Module.rank ℝ
      ↥(extendedPriorSubspace V W U ⊔
        Submodule.span ℝ
          (((Finset.Ico cut (posSVCount V W)).image (ellipsoidAxis V W)) : Set H)) ≤
      (i : Cardinal) := by
  have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
    (Submodule.inclusion_injective hUV)
  let Rfin : Finset H := (Finset.Ico cut (posSVCount V W)).image (ellipsoidAxis V W)
  let R : Submodule ℝ H := Submodule.span ℝ (Rfin : Set H)
  let S : Submodule ℝ H := extendedPriorSubspace V W U ⊔ R
  have hUhat_le_V : extendedPriorSubspace V W U ≤ V := by
    refine sup_le hUV ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact (suitableRightBasis V W j).2
  have hUhat_fin : FiniteDimensional ℝ (extendedPriorSubspace V W U) :=
    Module.Finite.of_injective (Submodule.inclusion hUhat_le_V)
      (Submodule.inclusion_injective hUhat_le_V)
  have hR_fin : FiniteDimensional ℝ R :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  have hR_dim : Module.finrank ℝ R ≤ i - kStar V W U := by
    refine (finrank_span_finset_le_card Rfin).trans (Finset.card_image_le.trans ?_)
    rw [Nat.card_Ico]
    omega
  have hS_fin : FiniteDimensional ℝ S := inferInstance
  change Module.rank ℝ S ≤ (i : Cardinal)
  rw [← Module.finrank_eq_rank]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (extendedPriorSubspace V W U) R
  have hUhat_dim := finrank_extendedPriorSubspace_le V W hUV
  have hle : Module.finrank ℝ S ≤ i := by
    change Module.finrank ℝ ↥(extendedPriorSubspace V W U ⊔ R) ≤ i
    omega
  exact_mod_cast hle

private theorem norm_sq_truncated_ellipsoid_rem {cut : ℕ}
    (hp_le_cut : unitSVCount V W ≤ cut) (hcut_le_q : cut ≤ posSVCount V W)
    (a : Fin (Module.finrank ℝ W) → ℝ) (c : ℕ → ℝ) {z : H} (hz : z ∈ Wᗮ ⊓ Vᗮ) :
    ‖(∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j) + z +
        (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))‖ ^ 2 =
      (∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j ^ 2) + ‖z‖ ^ 2 +
        (∑ j : Fin (Module.finrank ℝ W), a j ^ 2) := by
  let b' : ℕ → ℝ := fun j ↦ if j < cut then c j else 0
  have hcomb := norm_sq_four_way_combination V W a b' z hz 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
    zero_pow two_ne_zero] at hcomb
  have hsum_vec :
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b' j • ellipsoidAxis V W j) =
      ∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j := by
    rw [← Finset.sum_Ico_consecutive (fun j ↦ b' j • ellipsoidAxis V W j) hp_le_cut hcut_le_q]
    have h1 : (∑ j ∈ Finset.Ico (unitSVCount V W) cut, b' j • ellipsoidAxis V W j) =
        ∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; dsimp only [b']; rw [ite_eq_left hj.2]
    have h2 : (∑ j ∈ Finset.Ico cut (posSVCount V W), b' j • ellipsoidAxis V W j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; dsimp only [b']
        rw [ite_eq_right (not_lt.mpr hj.1), zero_smul]
    rw [h1, h2, add_zero]
  have hsum_sq :
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b' j ^ 2) =
      ∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j ^ 2 := by
    rw [← Finset.sum_Ico_consecutive (fun j ↦ b' j ^ 2) hp_le_cut hcut_le_q]
    have h1 : (∑ j ∈ Finset.Ico (unitSVCount V W) cut, b' j ^ 2) =
        ∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; dsimp only [b']; rw [ite_eq_left hj.2]
    have h2 : (∑ j ∈ Finset.Ico cut (posSVCount V W), b' j ^ 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; dsimp only [b']; rw [ite_eq_right (not_lt.mpr hj.1),
          zero_pow two_ne_zero]
    rw [h1, h2, add_zero]
  have hrem_eq :
      (∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j) + z +
        (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)) =
      (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H)) +
      (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        b' j • ellipsoidAxis V W j) + z := by
    rw [hsum_vec]; abel
  rw [hrem_eq, hcomb, hsum_sq]
  ring

/-- Upper bound $\kappa_i(\mathcal{M}_{\mathrm{post}}) \le \bar{\kappa}_i$ obtained by truncating
the principal axes of `unionEllipsoidBody V W ε εhat` above `extendedPriorSubspace V W U`. -/
theorem ekolmogorovWidth_posterior_le_kwUpperBound1 [CompleteSpace H]
    {U : Submodule ℝ H} (hUV : U ≤ V) {M : Set H} {ε εhat : ℝ}
    (hε : 0 ≤ ε) (hεhat : 0 ≤ εhat)
    (hM : M ⊆ degenerateEllipsoid U ε ∩ degenerateEllipsoid V εhat) (i : ℕ) :
    ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V εhat) M) i ≤
      kwUpperBound1 V W U ε εhat i := by
  classical
  have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
    (Submodule.inclusion_injective hUV)
  rw [kwUpperBound1_def]
  split_ifs with hlt_kstar hlt_n
  · exact le_top
  · push Not at hlt_kstar
    have hkstar_lt_n : kStar V W U < Module.finrank ℝ V := lt_of_le_of_lt hlt_kstar hlt_n
    have hkstar_eq : kStar V W U = Module.finrank ℝ U + (Module.finrank ℝ V - posSVCount V W) := by
      rw [kStar_def] at hkstar_lt_n ⊢
      exact min_eq_right (le_of_not_ge fun hge ↦ by
        rw [min_eq_left hge] at hkstar_lt_n
        exact (lt_irrefl _ hkstar_lt_n))
    have hq_le_n : posSVCount V W ≤ Module.finrank ℝ V := posSVCount_le_finrank_left V W
    set r : ℕ := posSVCount V W - (i - kStar V W U)
    set idx : ℕ := posSVCount V W - 1 - (i - kStar V W U)
    have hidx_eq : idx = r - 1 := by omega
    have hidx_lt_q : idx < posSVCount V W := by omega
    have hlam_idx_pos : 0 < crossSingularValue V W idx :=
      (crossSingularValue_pos_iff V W).mpr hidx_lt_q
    set cut : ℕ := max (unitSVCount V W) r
    have hp_le_cut : unitSVCount V W ≤ cut := le_max_left _ _
    have hcut_le_q : cut ≤ posSVCount V W := max_le (unitSVCount_le_posSVCount V W) (by omega)
    let Rfin : Finset H := (Finset.Ico cut (posSVCount V W)).image (ellipsoidAxis V W)
    let R : Submodule ℝ H := Submodule.span ℝ (Rfin : Set H)
    let S : Submodule ℝ H := extendedPriorSubspace V W U ⊔ R
    have hS_rank : Module.rank ℝ S ≤ i :=
      rank_extendedPrior_sup_tailAxes_le V W hUV hlt_kstar (le_max_right _ _)
    have hbound_nonneg : 0 ≤ (ε + εhat) * (crossSingularValue V W idx)⁻¹ := by positivity
    refine ekolmogorovWidth_le_ofReal_of_forall_infDist_le hS_rank hbound_nonneg fun x hx ↦ ?_
    have hx_union :
        x ∈ degenerateEllipsoid V εhat ∩ (⋃ h ∈ degenerateEllipsoid U ε, obsFiber W h) :=
      posteriorManifold_mono W Set.Subset.rfl (hM.trans Set.inter_subset_left) hx
    obtain ⟨uhat, huhat, y, ⟨a, b, z, hz, hrad, ha_sq, rfl⟩, rfl⟩ :=
      (mem_degenerateEllipsoid_inter_biUnion_obsFiber_iff V W hUV hε hεhat x).mp hx_union
    let c : ℕ → ℝ := fun j ↦
      if hjW : j < Module.finrank ℝ W then
        (crossSingularValue V W j)⁻¹ *
          (Real.sqrt (1 - crossSingularValue V W j ^ 2) * a ⟨j, hjW⟩ - b j)
      else 0
    let sIn : H := uhat + ∑ j ∈ Finset.Ico cut (posSVCount V W), c j • ellipsoidAxis V W j
    let rem : H :=
      (∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j) + z +
      (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))
    have hsIn_mem : sIn ∈ S := by
      refine Submodule.add_mem_sup huhat ?_
      refine Submodule.sum_mem R fun j hj ↦ ?_
      exact R.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))
    have hdecomp_x : uhat + ((∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W),
        c j • ellipsoidAxis V W j) + z +
        (∑ j : Fin (Module.finrank ℝ W), a j • ((suitableLeftBasis V W j : W) : H))) =
        sIn + rem := by
      have hsplit_sum :
          (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), c j • ellipsoidAxis V W j) =
          (∑ j ∈ Finset.Ico (unitSVCount V W) cut, c j • ellipsoidAxis V W j) +
          (∑ j ∈ Finset.Ico cut (posSVCount V W), c j • ellipsoidAxis V W j) :=
        (Finset.sum_Ico_consecutive (fun j ↦ c j • ellipsoidAxis V W j) hp_le_cut hcut_le_q).symm
      dsimp only [sIn, rem]
      rw [hsplit_sum]
      abel
    have hdist_le_rem : Metric.infDist (sIn + rem) (S : Set H) ≤ ‖rem‖ := by
      calc
        Metric.infDist (sIn + rem) (S : Set H) ≤ dist (sIn + rem) sIn :=
          Metric.infDist_le_dist_of_mem hsIn_mem
        _ = ‖rem‖ := by simp [dist_eq_norm]
    rw [hdecomp_x]
    refine hdist_le_rem.trans ?_
    suffices hsq_le : ‖rem‖ ^ 2 ≤ ((ε + εhat) * (crossSingularValue V W idx)⁻¹) ^ 2 from
      (pow_le_pow_iff_left₀ (norm_nonneg _) hbound_nonneg two_ne_zero).mp hsq_le
    rw [norm_sq_truncated_ellipsoid_rem V W hp_le_cut hcut_le_q a c hz]
    have hbz_sq :
        (∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2) + ‖z‖ ^ 2 ≤ εhat ^ 2 := by
      have ha_tail : 0 ≤ ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Module.finrank ℝ W) ↦ posSVCount V W ≤ (j : ℕ)), a j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    by_cases hr_le_p : r ≤ unitSVCount V W
    · have hcut_eq : cut = unitSVCount V W := max_eq_left hr_le_p
      have hidx_lt_p : idx < unitSVCount V W := by omega
      have hlam_one : crossSingularValue V W idx = 1 :=
        (crossSingularValue_eq_one_iff V W).mpr hidx_lt_p
      rw [hcut_eq, Finset.Ico_self, Finset.sum_empty, zero_add, hlam_one, inv_one, mul_one]
      have hz_le : ‖z‖ ^ 2 ≤ εhat ^ 2 := by
        have h2 : 0 ≤ ∑ j ∈ Finset.Ico (unitSVCount V W) (posSVCount V W), b j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      nlinarith
    · have hp_lt_r : unitSVCount V W < r := Nat.lt_of_not_ge hr_le_p
      have hcut_eq : cut = r := max_eq_right hp_lt_r.le
      rw [hcut_eq, hidx_eq]
      exact ellipsoid_tail_norm_sq_le V W hp_lt_r (by omega) hε hεhat ha_sq hbz_sq
  · push Not at hlt_n
    calc
      ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V εhat) M) i
          ≤ ekolmogorovWidth (degenerateEllipsoid V εhat) i :=
            ekolmogorovWidth_mono_set (posteriorManifold_subset_prior W _ M) i
      _ ≤ ENNReal.ofReal εhat :=
            ekolmogorovWidth_degenerateEllipsoid_le V hεhat hlt_n

/-- Joint upper bound on the Kolmogorov $i$-width of the posterior manifold: if
$\mathcal{M} \subseteq \Sigma \cap \mathcal{M}_{\mathrm{prior}}$, where
$\Sigma = \{h : \mathrm{dist}(h, U) \le \epsilon\}$ and
$\mathcal{M}_{\mathrm{prior}} = \{h : \mathrm{dist}(h, V) \le \hat{\epsilon}\}$ with $U \le V$
and $\epsilon, \hat{\epsilon} \ge 0$, then for every $i \in \mathbb{N}$,
$$\kappa_i(\mathcal{M}_{\mathrm{post}}) \le \min\bigl(\bar{\kappa}_i,
  \bar{\bar{\kappa}}_i\bigr).$$ -/
theorem ekolmogorovWidth_posterior_le_min [CompleteSpace H]
    {U : Submodule ℝ H} (hUV : U ≤ V) {M : Set H} {ε εhat : ℝ}
    (hε : 0 ≤ ε) (hεhat : 0 ≤ εhat)
    (hM : M ⊆ degenerateEllipsoid U ε ∩ degenerateEllipsoid V εhat) (i : ℕ) :
    ekolmogorovWidth (posteriorManifold W (degenerateEllipsoid V εhat) M) i ≤
      min (kwUpperBound1 V W U ε εhat i) (kwUpperBound2 W U ε i) :=
  le_min
    (ekolmogorovWidth_posterior_le_kwUpperBound1 V W hUV hε hεhat hM i)
    (ekolmogorovWidth_posterior_le_kwUpperBound2 V W hε hM i)

/-! ### Extreme Regimes ($V \le W$ and $W \perp V$) -/

/-- Complete observation of the prior subspace ($V \le W$): when $V \le W$, we have
$p = q = \dim V$, $\lambda_j = 1$ for all $j < \dim V$, $k^* = \dim U$, and
$\bar{\kappa}_i = \epsilon + \hat{\epsilon}$ for $\dim U \le i < \dim V$. -/
theorem kwUpperBound1_of_le {U : Submodule ℝ H} (hUV : U ≤ V) (hVW : V ≤ W)
    {ε εhat : ℝ} {i : ℕ} (hi1 : Module.finrank ℝ U ≤ i) (hi2 : i < Module.finrank ℝ V) :
    unitSVCount V W = Module.finrank ℝ V ∧
      posSVCount V W = Module.finrank ℝ V ∧
      kStar V W U = Module.finrank ℝ U ∧
      kwUpperBound1 V W U ε εhat i = ENNReal.ofReal (ε + εhat) := by
  have hp : unitSVCount V W = Module.finrank ℝ V := by
    rw [unitSVCount_eq_finrank_inf V W, inf_eq_right.mpr hVW]
  have hq : posSVCount V W = Module.finrank ℝ V :=
    le_antisymm (posSVCount_le_finrank_left V W) (hp ▸ unitSVCount_le_posSVCount V W)
  have hkstar : kStar V W U = Module.finrank ℝ U := by
    rw [kStar_def, hq, Nat.sub_self, add_zero]
    have : FiniteDimensional ℝ U := Module.Finite.of_injective (Submodule.inclusion hUV)
      (Submodule.inclusion_injective hUV)
    exact min_eq_right (Submodule.finrank_mono hUV)
  have hbound : kwUpperBound1 V W U ε εhat i = ENNReal.ofReal (ε + εhat) := by
    rw [kwUpperBound1_def, hkstar, ite_eq_right (not_lt.mpr hi1), ite_eq_left hi2]
    have hlt_p : posSVCount V W - 1 - (i - Module.finrank ℝ U) < unitSVCount V W := by omega
    rw [(crossSingularValue_eq_one_iff V W).mpr hlt_p, inv_one, mul_one]
  exact ⟨hp, hq, hkstar, hbound⟩

/-- Completely uninformative observations ($V \perp W$): when $V \perp W$, we have $p = q = 0$,
$\lambda_j = 0$ for all $j$, $k^* = \dim V$, and $\bar{\kappa}_i = \infty$ for $i < \dim V$ while
$\bar{\kappa}_i = \hat{\epsilon}$ for $i \ge \dim V$. -/
theorem kwUpperBound1_of_isOrtho (U : Submodule ℝ H) (horth : V ⟂ W) (ε εhat : ℝ) (i : ℕ) :
    unitSVCount V W = 0 ∧
      posSVCount V W = 0 ∧
      kStar V W U = Module.finrank ℝ V ∧
      kwUpperBound1 V W U ε εhat i =
        if i < Module.finrank ℝ V then ⊤ else ENNReal.ofReal εhat := by
  have hq : posSVCount V W = 0 := by
    rw [posSVCount_eq_finrank_map_starProjection]
    have hmap0 : V.map W.starProjection.toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨v, hv, rfl⟩
      exact (Submodule.starProjection_apply_eq_zero_iff W).mpr (horth hv)
    rw [hmap0, finrank_bot]
  have hp : unitSVCount V W = 0 := Nat.eq_zero_of_le_zero (hq ▸ unitSVCount_le_posSVCount V W)
  have hkstar : kStar V W U = Module.finrank ℝ V := by
    rw [kStar_def, hq, Nat.sub_zero]
    exact min_eq_left (Nat.le_add_left _ _)
  have hbound : kwUpperBound1 V W U ε εhat i =
      if i < Module.finrank ℝ V then ⊤ else ENNReal.ofReal εhat := by
    rw [kwUpperBound1_def, hkstar]
    by_cases hi : i < Module.finrank ℝ V
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
  exact ⟨hp, hq, hkstar, hbound⟩

end MainTheoremAndRegimes

end Papers.arxiv_1609_08821
