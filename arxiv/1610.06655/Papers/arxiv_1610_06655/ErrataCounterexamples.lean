module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouassim Bara, Seddik Djouadi, Judy Day,
   Suzanne Lenhart, "Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$
   Type Objectives", arXiv:1610.06655, https://arxiv.org/abs/1610.06655. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06655.SingularArc
public import Papers.arxiv_1610_06655.L2ConstrainedControl

import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Compiled Source Typographical Discrepancies

Explicit numerical counterexamples on `baselinePatientParams`, `paperL1Weights`, and
`paperL2Weights` demonstrating the typographical and algebraic slips in `Table 1`
(`\label{tab:tabpar}`), **Theorem 1** (`\label{Eq:adj2}`, `(12)`, `(13)` / `\label{Eq:adj4}`),
Section 4.1.1 (`(23)`–`(26)` / `\label{eq:phi2}`, `\label{eq:pphi1}`, `\label{Eq:theta1}`,
`\label{Eq:theta2}`), and Section 4.2.2 (`(60)` / `\label{Eq:end}` and line 750) of
`baraOClenhart_041017_JD.tex`.

## Main declarations

- `Papers.«arxiv-1610.06655».table1_printed_rs_mismatch`: Table 1 (`r = c_∞² k_{dn}`,
  `s = k_{dn}` vs exact `x_{dn}`).
- `Papers.«arxiv-1610.06655».eqAdj2_printed_mismatch`: unnumbered `\label{Eq:adj2}` in Theorem 1.
- `Papers.«arxiv-1610.06655».eq12_printed_adj3_mismatch`: equation `(12)` (`λ̇₃`) in Theorem 1.
- `Papers.«arxiv-1610.06655».eq13_printed_adj4_mismatch`: equation `(13)` (`\label{Eq:adj4}`) in
  Theorem 1.
- `Papers.«arxiv-1610.06655».eq23_printed_phi2_mismatch`: equation `(23)` (`\label{eq:phi2}`).
- `Papers.«arxiv-1610.06655».eq24_printed_pphi1_mismatch`: equation `(24)` (`\label{eq:pphi1}`).
- `Papers.«arxiv-1610.06655».eq25_printed_theta1_mismatch`: equation `(25)` (`\label{Eq:theta1}`).
- `Papers.«arxiv-1610.06655».eq26_printed_theta2_mismatch`: equation `(26)` (`\label{Eq:theta2}`).
- `Papers.«arxiv-1610.06655».eq60_printed_double_count_mismatch`: equation `(60)` (`\label{Eq:end}`)
  double-counting `-λ_{sa}` already in `ℋ`.
- `Papers.«arxiv-1610.06655».line750_printed_dHdup_mismatch`: line 750 printing `∂ℋ/∂u_p` for
  `∂ℋ/∂u_a = 2 b₂ u_a + λ₄`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Table 1 (`\label{tab:tabpar}`, lines 225 and 230): `table1_printed_rs_mismatch`.
- Section 4.1 (`\label{Eq:adj2}`, `(12)`, `(13)` / `\label{Eq:adj4}`, lines 394–409):
  `eqAdj2_printed_mismatch`, `eq12_printed_adj3_mismatch`, `eq13_printed_adj4_mismatch`.
- Section 4.1.1 (`(23)`–`(26)` / `\label{eq:phi2}`, `\label{eq:pphi1}`, `\label{Eq:theta1}`,
  `\label{Eq:theta2}`, lines 482–508): `eq23_printed_phi2_mismatch`, `eq24_printed_pphi1_mismatch`,
  `eq25_printed_theta1_mismatch`, `eq26_printed_theta2_mismatch`.
- Section 4.2.2 (`(60)` / `\label{Eq:end}`, line 748, and prose line 750):
  `eq60_printed_double_count_mismatch`, `line750_printed_dHdup_mismatch`.
-/

noncomputable section
public section

namespace Papers.arxiv_1610_06655

private lemma baselineReducedParams_fields :
    let ρ := baselinePatientParams.toReducedParams
    ρ.a = baselinePatientParams.k_pg ∧
    ρ.b = baselinePatientParams.k_pg / baselinePatientParams.p_inf ∧
    ρ.c = baselinePatientParams.k_pm * baselinePatientParams.s_m ∧
    ρ.d = baselinePatientParams.mu_m ∧
    ρ.e = baselinePatientParams.k_mp ∧
    ρ.g = baselinePatientParams.c_inf ^ 2 ∧
    ρ.h = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.s_nr *
      baselinePatientParams.k_np ∧
    ρ.i = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.s_nr *
      baselinePatientParams.k_nn ∧
    ρ.j = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.s_nr *
      baselinePatientParams.k_nd ∧
    ρ.k = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_np ∧
    ρ.l = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_nn ∧
    ρ.m = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_nd ∧
    ρ.n = baselinePatientParams.mu_nr ∧
    ρ.o = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.mu_nr ∧
    ρ.p = baselinePatientParams.mu_n ∧
    ρ.q = baselinePatientParams.c_inf ^ 12 * baselinePatientParams.k_dn ∧
    ρ.r = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.x_dn ∧
    ρ.s = baselinePatientParams.x_dn ∧
    ρ.t = baselinePatientParams.c_inf ^ 12 ∧
    ρ.u = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_cn ∧
    ρ.v = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_cn *
      baselinePatientParams.k_cnd ∧
    ρ.w = baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_cnd ∧
    ρ.z = baselinePatientParams.k_pn * baselinePatientParams.c_inf ^ 2 ∧
    ρ.s_c = baselinePatientParams.s_c ∧
    ρ.mu_d = baselinePatientParams.mu_d ∧
    ρ.mu_c = baselinePatientParams.mu_c :=
  ⟨baselinePatientParams.toReducedParams_a, baselinePatientParams.toReducedParams_b,
    baselinePatientParams.toReducedParams_c, baselinePatientParams.toReducedParams_d,
    baselinePatientParams.toReducedParams_e, baselinePatientParams.toReducedParams_g,
    baselinePatientParams.toReducedParams_h, baselinePatientParams.toReducedParams_i,
    baselinePatientParams.toReducedParams_j, baselinePatientParams.toReducedParams_k,
    baselinePatientParams.toReducedParams_l, baselinePatientParams.toReducedParams_m,
    baselinePatientParams.toReducedParams_n, baselinePatientParams.toReducedParams_o,
    baselinePatientParams.toReducedParams_p, baselinePatientParams.toReducedParams_q,
    baselinePatientParams.toReducedParams_r, baselinePatientParams.toReducedParams_s,
    baselinePatientParams.toReducedParams_t, baselinePatientParams.toReducedParams_u,
    baselinePatientParams.toReducedParams_v, baselinePatientParams.toReducedParams_w,
    baselinePatientParams.toReducedParams_z, baselinePatientParams.toReducedParams_s_c,
    baselinePatientParams.toReducedParams_mu_d, baselinePatientParams.toReducedParams_mu_c⟩

private lemma vec4_test_eval :
    (![1, 1, 1, 2] : Fin 4 → ℝ) 0 = 1 ∧ (![1, 1, 1, 2] : Fin 4 → ℝ) 1 = 1 ∧
      (![1, 1, 1, 2] : Fin 4 → ℝ) 2 = 1 ∧ (![1, 1, 1, 2] : Fin 4 → ℝ) 3 = 2 := by
  simp

private lemma lam_sing_eval :
    (![1, -1, 1, -50] : Fin 4 → ℝ) 0 = 1 ∧ (![1, -1, 1, -50] : Fin 4 → ℝ) 1 = -1 ∧
      (![1, -1, 1, -50] : Fin 4 → ℝ) 2 = 1 ∧ (![1, -1, 1, -50] : Fin 4 → ℝ) 3 = -50 := by
  simp

private lemma lam_ones_eval :
    (![1, 1, 1, 1] : Fin 4 → ℝ) 0 = 1 ∧ (![1, 1, 1, 1] : Fin 4 → ℝ) 1 = 1 ∧
      (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 ∧ (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := by
  simp

/-- **Counterexample to Table 1 (`\label{tab:tabpar}`, lines 225 and 230).**
Using the printed formulas `r_printed = c_∞² k_{dn}` and `s_printed = k_{dn}` on
`baselinePatientParams` disagrees with equation `(3)` (`\label{eq:mod3}`) at `x = (1, 1, 1, 2)`. -/
theorem table1_printed_rs_mismatch :
    let ρ := baselinePatientParams.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let r_printed := baselinePatientParams.c_inf ^ 2 * baselinePatientParams.k_dn
    let s_printed := baselinePatientParams.k_dn
    ρ.q * (x 1) ^ 6 / ((r_printed + s_printed * (x 3) ^ 2) ^ 6 + ρ.t * (x 1) ^ 6) -
        ρ.mu_d * x 2 ≠
      immuneDrift baselinePatientParams x 2 := by
  dsimp only
  rw [immuneDrift_two]
  simp only [hillInhibition_apply, baselineReducedParams_fields, baselinePatientParams_fields,
    vec4_test_eval]
  norm_num

/-- **Counterexample to unnumbered `\label{Eq:adj2}` (lines 394–397).**
For any objective weights `w`, the printed formula for `λ̇₂` flips the sign of
`λ₁ (z P / (g + C_a²))` and writes `6 q t N¹¹` instead of `6 q (r + s C_a²)⁶ N⁵` in the `λ₃`
numerator; it disagrees with `l1AdjointRhs ⋯ 1` at `baselinePatientParams` and `(1, 1, 1, 2)`. -/
theorem eqAdj2_printed_mismatch (w : L1ObjectiveWeights) :
    let ρ := baselinePatientParams.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    let printed_adj2 :=
      -w.a₂ - lam 0 * (ρ.z * x 0 / reducedDelta1 ρ x) -
        lam 1 * (ρ.i * (ρ.n * (x 3) ^ 2 + ρ.o) / reducedDelta2 ρ x ^ 2 - ρ.p) -
        lam 2 * (6 * ρ.q * ρ.t * (x 1) ^ 11 / reducedDelta3 ρ x ^ 2) -
        lam 3 * (ρ.u * (ρ.g + (x 3) ^ 2) / reducedDelta4 ρ x ^ 2)
    printed_adj2 ≠ l1AdjointRhs baselinePatientParams w x lam 1 := by
  dsimp only
  intro h
  rw [l1AdjointRhs_one] at h
  simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply,
    baselineReducedParams_fields, baselinePatientParams_fields, vec4_test_eval, lam_ones_eval] at h
  norm_num at h
  linarith

/-- **Counterexample to Equation `(12)` (lines 400–404).**
For any objective weights `w`, the printed formula for `λ̇₃` writes `v (g + C_a⁴) / (g + w D + N)²`
instead of `v (g + C_a²) / (g + C_a² + w D + g N)²`; it disagrees with `l1AdjointRhs ⋯ 2`. -/
theorem eq12_printed_adj3_mismatch (w : L1ObjectiveWeights) :
    let ρ := baselinePatientParams.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    let printed_adj3 :=
      -w.a₃ - lam 1 * (ρ.j * (ρ.n * (x 3) ^ 2 + ρ.o) / reducedDelta2 ρ x ^ 2) +
        lam 2 * ρ.mu_d -
        lam 3 * (ρ.v * (ρ.g + (x 3) ^ 4) / (ρ.g + ρ.w * x 2 + x 1) ^ 2)
    printed_adj3 ≠ l1AdjointRhs baselinePatientParams w x lam 2 := by
  dsimp only
  intro h
  rw [l1AdjointRhs_two] at h
  simp only [reducedDelta2_apply, baselineReducedParams_fields, baselinePatientParams_fields,
    vec4_test_eval, lam_ones_eval] at h
  norm_num at h

/-- **Counterexample to Equation `(13)` (`\label{Eq:adj4}`, lines 406–409).**
For any objective weights `w`, the printed formula for `λ̇₄` omits `C_a` in the `λ₃` numerator and
reverses the sign of `2 (u N + v D) C_a / Δ₄²` inside the `λ₄` bracket; it disagrees with
`l1AdjointRhs ⋯ 3`. -/
theorem eq13_printed_adj4_mismatch (w : L1ObjectiveWeights) :
    let ρ := baselinePatientParams.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    let printed_adj4 :=
      -w.a₄ - 2 * lam 0 * (ρ.z * x 0 * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        lam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
          reducedDelta2 ρ x ^ 2) +
        lam 2 * (12 * ρ.q * ρ.s * (x 1) ^ 6 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 5 /
          reducedDelta3 ρ x ^ 2) -
        lam 3 * (2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 2 - ρ.mu_c)
    printed_adj4 ≠ l1AdjointRhs baselinePatientParams w x lam 3 := by
  dsimp only
  intro h
  rw [l1AdjointRhs_three] at h
  simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply,
    baselineReducedParams_fields, baselinePatientParams_fields, vec4_test_eval, lam_ones_eval] at h
  norm_num at h
  linarith

/-- **Counterexample to Equation `(23)` (`\label{eq:phi2}`, lines 482–486).**
For any objective weights `w`, the printed formula for `φ̇₂` retains `-2 (u N + v D) C_a / Δ₄²`
and `- k_c` in the `λ₄` term but omits `C_a` in the `λ₃` numerator; it disagrees with
`switchingPhi2Deriv1`. -/
theorem eq23_printed_phi2_mismatch (w : L1ObjectiveWeights) :
    let ρ := baselinePatientParams.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    let printed_phi2' :=
      -w.a₄ - 2 * lam 0 * (ρ.z * x 0 * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        lam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
          reducedDelta2 ρ x ^ 2) +
        lam 2 * (12 * ρ.q * ρ.s * (x 1) ^ 6 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 5 /
          reducedDelta3 ρ x ^ 2) -
        lam 3 * (-2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 2 - ρ.mu_c)
    printed_phi2' ≠ switchingPhi2Deriv1 baselinePatientParams w x lam := by
  dsimp only
  intro h
  rw [switchingPhi2Deriv1_apply] at h
  simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply,
    baselineReducedParams_fields, baselinePatientParams_fields, vec4_test_eval, lam_ones_eval] at h
  norm_num at h

/-- **Counterexample to Equation `(24)` (`\label{eq:pphi1}`, lines 490–495).**
Even along the singular locus `φ₁ = φ₂ = 0` (`λ₂ = -b₁`, `λ₄ = -b₂`) and evaluating with exact
`θ₁, θ₂`, the printed right-hand side of `(24)` reverses the sign of `b₂` in the `Ḋ` bracket,
mis-groups `(s_c + (u N + v D)) / Δ₄`, and omits the `λ̇₃, λ̇₄` terms; it disagrees with
`switchingPhi2Deriv2`. -/
theorem eq24_printed_pphi1_mismatch :
    let θ := baselinePatientParams
    let w := paperL1Weights
    let ρ := θ.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, -w.b₁, 1, -w.b₂]
    let u : Fin 2 → ℝ := ![0, 0]
    let f := reducedImmuneDrift ρ x
    let dlam := l1AdjointRhs θ w x lam
    let θ₁ := singularTheta1 θ x lam
    let θ₂ := singularTheta2 θ x lam
    let printed_pphi1 :=
      (-2 * lam 0 * ρ.z * x 1 * x 3 / reducedDelta1 ρ x ^ 2 -
          2 * w.b₁ * ρ.n * x 3 * ρ.h / reducedDelta2 ρ x ^ 2 +
          4 * w.b₁ * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.k /
            reducedDelta2 ρ x ^ 3) * f 0 +
        θ₁ * f 1 +
        (-2 * w.b₁ * ρ.n * x 3 * ρ.j / reducedDelta2 ρ x ^ 2 +
          4 * w.b₁ * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.m /
            reducedDelta2 ρ x ^ 3 +
          w.b₂ * (2 * ρ.v * x 3 / reducedDelta4 ρ x ^ 2 -
            2 * (2 * ρ.u * x 1 + 2 * ρ.v * x 2) * x 3 * ρ.w / reducedDelta4 ρ x ^ 3)) * f 2 +
        θ₂ * ((ρ.s_c + (ρ.u * x 1 + ρ.v * x 2)) / reducedDelta4 ρ x - ρ.mu_c * x 3) -
        2 * dlam 0 * (ρ.z * x 0 * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        dlam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
          reducedDelta2 ρ x ^ 2) +
        θ₁ * u 0 + θ₂ * u 1
    switchingFunction1 w lam = 0 ∧ switchingFunction2 w lam = 0 ∧
      printed_pphi1 ≠ switchingPhi2Deriv2 θ w x lam u := by
  refine ⟨by simp [switchingFunction1_apply], by simp [switchingFunction2_apply], ?_⟩
  intro h
  rw [switchingPhi2Deriv2_apply, switchingPhi2Deriv2Drift_apply] at h
  dsimp only at h
  generalize singularTheta1 baselinePatientParams ![1, 1, 1, 2]
    ![1, -paperL1Weights.b₁, 1, -paperL1Weights.b₂] = T1 at h
  simp only [reducedImmuneDrift_zero, reducedImmuneDrift_one, reducedImmuneDrift_two,
    reducedImmuneDrift_three, l1AdjointRhs_zero, l1AdjointRhs_one, l1AdjointRhs_two,
    l1AdjointRhs_three, singularThetaP_apply, singularThetaD_apply,
    singularTheta2_apply, reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply,
    reducedDelta4_apply, baselineReducedParams_fields, baselinePatientParams_fields,
    paperL1Weights_fields, vec4_test_eval, lam_sing_eval, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  norm_num at h
  linarith

/-- **Counterexample to Equation `(25)` (`\label{Eq:theta1}`, lines 498–501).**
Along `λ₂ = -b₁`, `λ₄ = -b₂`, the printed expression for `θ₁` omits `C_a` in both `λ₃` terms and
substitutes `+b₂` instead of `-b₂`; it disagrees with `singularTheta1` at `x = (1, 1, 1, 2)`. -/
theorem eq25_printed_theta1_mismatch :
    let θ := baselinePatientParams
    let w := paperL1Weights
    let ρ := θ.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, -w.b₁, 1, -w.b₂]
    let printed_theta1 :=
      -2 * (lam 0 * ρ.z * x 0 * x 3 / reducedDelta1 ρ x ^ 2) -
        2 * w.b₁ * ρ.n * ρ.i * x 3 / reducedDelta2 ρ x ^ 2 +
        4 * w.b₁ * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.l /
          reducedDelta2 ρ x ^ 3 +
        72 * ρ.q * ρ.s * (x 1) ^ 5 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 5 /
          reducedDelta3 ρ x ^ 2 * lam 2 -
        144 * lam 2 * ρ.q * ρ.s * (x 1) ^ 11 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 5 * ρ.t /
          reducedDelta3 ρ x ^ 3 +
        w.b₂ * (2 * ρ.u * x 3 / reducedDelta4 ρ x ^ 2 -
          2 * (2 * ρ.u * x 1 + 2 * ρ.v * x 2) * x 3 * ρ.g / reducedDelta4 ρ x ^ 3)
    printed_theta1 ≠ singularTheta1 θ x lam := by
  dsimp only
  rw [singularTheta1_apply]
  dsimp only
  simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply,
    baselineReducedParams_fields, baselinePatientParams_fields, paperL1Weights_fields,
    vec4_test_eval, lam_sing_eval]
  norm_num

/-- **Counterexample to Equation `(26)` (`\label{Eq:theta2}`, lines 505–508).**
Even after replacing the undefined symbol `f` with `z`, the printed expression for `θ₂` writes
`C_a` for `C_a²` in the two printed `λ₃` terms and omits the product-rule term
`12 λ₃ q s N⁶ (s C_a² + r)⁵ / Δ₃²`; it disagrees with `singularTheta2` at `x = (1, 1, 1, 2)`. -/
theorem eq26_printed_theta2_mismatch :
    let θ := baselinePatientParams
    let ρ := θ.toReducedParams
    let x : Fin 4 → ℝ := ![1, 1, 1, 2]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    let printed_theta2 :=
      8 * (lam 0 * ρ.z * x 0 * x 1 * (x 3) ^ 2 / reducedDelta1 ρ x ^ 3) -
        2 * (lam 0 * ρ.z * x 0 * x 1 / reducedDelta1 ρ x ^ 2) -
        8 * (lam 1 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n ^ 2 * (x 3) ^ 2 /
          reducedDelta2 ρ x ^ 3) +
        2 * (lam 1 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n / reducedDelta2 ρ x ^ 2) +
        120 * lam 2 * (ρ.q * ρ.s ^ 2 * (x 1) ^ 6 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 4 * x 3 /
          reducedDelta3 ρ x ^ 2) -
        lam 3 * (-(2 * ρ.u * x 1 + 2 * ρ.v * x 2) / reducedDelta4 ρ x ^ 2 +
          4 * (2 * ρ.u * x 1 + 2 * ρ.v * x 2) * (x 3) ^ 2 / reducedDelta4 ρ x ^ 3) -
        288 * lam 2 * (ρ.q * ρ.s ^ 2 * (x 1) ^ 6 * (ρ.s * (x 3) ^ 2 + ρ.r) ^ 10 * x 3 /
          reducedDelta3 ρ x ^ 3)
    printed_theta2 ≠ singularTheta2 θ x lam := by
  dsimp only
  rw [singularTheta2_apply]
  dsimp only
  simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply,
    baselineReducedParams_fields, baselinePatientParams_fields, vec4_test_eval, lam_ones_eval]
  norm_num

/-- **Counterexample to Equation `(60)` (`\label{Eq:end}`, line 748).**
Because `pureStateAugmentedHamiltonian` already includes `λ_{sa} S₂(C_a)`, `-∂ℋ/∂C_a` equals
`pureStateAdjointRhs ⋯ 3 = l2AdjointRhs ⋯ 3 - λ_{sa}`, so `-∂ℋ/∂C_a - λ_{sa}` double-counts
`-λ_{sa}` whenever `λ_{sa} ≠ 0`. -/
theorem eq60_printed_double_count_mismatch :
    let θ := baselinePatientParams
    let w := paperL2Weights
    let x : Fin 4 → ℝ := ![1, 1, 1, 0.62]
    let u : Fin 2 → ℝ := ![0, 0]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦
        pureStateAugmentedHamiltonian θ w y u lam 0 1 0) D x ∧
      -D (Pi.single 3 1) = pureStateAdjointRhs θ w x lam 0 1 3 ∧
      -D (Pi.single 3 1) - 1 ≠ pureStateAdjointRhs θ w x lam 0 1 3 := by
  intro θ w x u lam
  have hx : ∀ i : Fin 4, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  obtain ⟨D, hD, hD_eq⟩ :=
    pureStateAdjointRhs_eq_neg_fderiv_augmented θ w hx u lam 0 1 0
  refine ⟨D, hD, ?_, ?_⟩
  · rw [hD_eq 3, neg_neg]
  · rw [hD_eq 3, neg_neg]
    norm_num

/-- **Counterexample to line 750 (`∂ℋ/∂u_p = 2 b₂ u_a + λ₄`).**
In Section 4.2.2, line 750 writes `∂ℋ/∂u_p` instead of `∂ℋ/∂u_a = 2 b₂ u_a + λ₄`. On
`paperL2Weights` (`b₁ = 1 ≠ 20 = b₂`) with `u = (1, 1)` and `λ = (1, 1, 1, 1)`, `∂ℋ/∂u_p = 3`
differs from `2 b₂ u_a + λ₄ = 41`, which equals `∂ℋ/∂u_a`. -/
theorem line750_printed_dHdup_mismatch :
    let θ := baselinePatientParams
    let w := paperL2Weights
    let x : Fin 4 → ℝ := ![1, 1, 1, 0.62]
    let u : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 4 → ℝ := ![1, 1, 1, 1]
    deriv (fun up ↦ pureStateAugmentedHamiltonian θ w x
      (fun j ↦ if j = 0 then up else u 1) lam 0 1 0) (u 0) ≠
        2 * w.b₂ * u 1 + lam 3 ∧
    deriv (fun ua ↦ pureStateAugmentedHamiltonian θ w x
      (fun j ↦ if j = 0 then u 0 else ua) lam 0 1 0) (u 1) =
        2 * w.b₂ * u 1 + lam 3 := by
  intro θ w x u lam
  obtain ⟨hup, hua⟩ := hasDerivAt_pureStateAugmentedHamiltonian_u θ w x u lam 0 1 0
  rw [hup.deriv, hua.deriv]
  dsimp only [w, u, lam]
  simp only [paperL2Weights_fields, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
  constructor <;> norm_num

end Papers.arxiv_1610_06655
