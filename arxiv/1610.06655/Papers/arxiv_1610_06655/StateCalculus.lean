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

public import Papers.arxiv_1610_06655.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Fréchet Differentiability and Continuity of the Immune State Drift Field

Open neighborhood extension of the algebraic equivalence between the original ODE system and the
rearranged rational drift `reducedImmuneDrift`, together with exact Fréchet derivatives
`reducedDriftFDeriv` and continuity on the safe denominator locus `IsSafeImmuneState`.

## Main declarations

- `Papers.«arxiv-1610.06655».IsSafeImmuneState`: open denominator-nonvanishing locus containing
  the non-negative octant `[0, ∞)^4`.
- `Papers.«arxiv-1610.06655».reducedDriftFDeriv`,
  `Papers.«arxiv-1610.06655».hasFDerivAt_reducedDrift`: exact Jacobian rows of
  `reducedImmuneDrift` on `IsSafeImmuneState`.
- `Papers.«arxiv-1610.06655».continuousOn_reducedDrift_safe`,
  `Papers.«arxiv-1610.06655».continuousOn_reducedDriftFDeriv_safe`: continuity of the drift vector
  field and its state Jacobian on `IsSafeImmuneState`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 3 (`\label{sec:optproblem}`, equation `(5)` / `\label{eq:simpmod}`, lines 211–217) and
  Section 4.1 (`\label{Eq:adj1}`–`\label{Eq:adj4}`, lines 391–409): state differentiation of the
  rearranged rational drift `f(x)`.

## Formalization notes

Exact rational Jacobian entries are used throughout; see `README.md` (`## Formalization Notes`)
for source display discrepancies.
-/

noncomputable section
public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1610_06655

private lemma hillInhibition_eq_reduced (θ : ImmuneParams) (C_a z : ℝ) :
    hillInhibition θ.c_inf C_a z = θ.c_inf ^ 2 * z / (θ.c_inf ^ 2 + C_a ^ 2) := by
  have hc0 : θ.c_inf ≠ 0 := θ.c_inf_pos.ne'
  have hden_ca : θ.c_inf ^ 2 + C_a ^ 2 ≠ 0 := by positivity
  rw [hillInhibition_apply]
  field_simp [hc0, hden_ca]

lemma immuneVectorField_zero_eq (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    immuneVectorField θ x u 0 =
      θ.k_pg * x 0 * (1 - x 0 / θ.p_inf) -
        θ.k_pm * θ.s_m * x 0 / (θ.mu_m + θ.k_mp * x 0) -
        θ.k_pn * hillInhibition θ.c_inf (x 3) (x 1) * x 0 := by
  rw [immuneVectorField_apply, immuneDrift_zero, immuneControlMatrix_zero, add_zero]

lemma immuneVectorField_one_eq (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    immuneVectorField θ x u 1 =
      θ.s_nr * immuneR θ (x 0) (x 1) (x 2) (x 3) /
        (θ.mu_nr + immuneR θ (x 0) (x 1) (x 2) (x 3)) - θ.mu_n * x 1 + u 0 := by
  rw [immuneVectorField_apply, immuneDrift_one, immuneControlMatrix_one]

lemma immuneVectorField_two_eq (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    immuneVectorField θ x u 2 =
      θ.k_dn * (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6 /
        (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6) - θ.mu_d * x 2 := by
  rw [immuneVectorField_apply, immuneDrift_two, immuneControlMatrix_two, add_zero]

lemma immuneVectorField_three_eq (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    immuneVectorField θ x u 3 =
      θ.s_c +
        θ.k_cn * hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2) /
          (1 + hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2)) - θ.mu_c * x 3 + u 1 := by
  rw [immuneVectorField_apply, immuneDrift_three, immuneControlMatrix_three]

/-- Open neighborhood of the non-negative octant where all rational denominators in the immune
response ODEs stay nonzero. -/
def IsSafeImmuneState (θ : ImmuneParams) (x : Fin 4 → ℝ) : Prop :=
  let ρ := θ.toReducedParams
  θ.mu_m + θ.k_mp * x 0 ≠ 0 ∧
    ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o ≠ 0 ∧
    ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g ≠ 0

@[simp, grind =]
lemma isSafeImmuneState_iff (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    IsSafeImmuneState θ x ↔
      θ.mu_m + θ.k_mp * x 0 ≠ 0 ∧
        θ.toReducedParams.k * x 0 + θ.toReducedParams.l * x 1 +
          θ.toReducedParams.m * x 2 + θ.toReducedParams.n * x 3 ^ 2 +
          θ.toReducedParams.o ≠ 0 ∧
        θ.toReducedParams.g * x 1 + θ.toReducedParams.w * x 2 + x 3 ^ 2 +
          θ.toReducedParams.g ≠ 0 :=
  Iff.rfl

private lemma reduced_positivity (θ : ImmuneParams) :
    0 < θ.toReducedParams.g ∧ 0 < θ.toReducedParams.o ∧
    0 ≤ θ.toReducedParams.k ∧ 0 ≤ θ.toReducedParams.l ∧
    0 ≤ θ.toReducedParams.m ∧ 0 ≤ θ.toReducedParams.n ∧
    0 < θ.toReducedParams.r ∧ 0 < θ.toReducedParams.s ∧
    0 < θ.toReducedParams.t ∧ 0 ≤ θ.toReducedParams.w := by
  rw [θ.toReducedParams_g, θ.toReducedParams_o, θ.toReducedParams_k, θ.toReducedParams_l,
    θ.toReducedParams_m, θ.toReducedParams_n, θ.toReducedParams_r, θ.toReducedParams_s,
    θ.toReducedParams_t, θ.toReducedParams_w]
  have hc := θ.c_inf_pos; have hnr := θ.mu_nr_pos; have hnp := θ.k_np_pos.le
  have hnn := θ.k_nn_pos.le; have hnd := θ.k_nd_pos.le; have hxdn := θ.x_dn_pos
  have hcnd := θ.k_cnd_pos.le
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity⟩

private lemma reduced_g_pos (θ : ImmuneParams) : 0 < θ.toReducedParams.g :=
  (reduced_positivity θ).1

private lemma reduced_r_pos (θ : ImmuneParams) : 0 < θ.toReducedParams.r :=
  (reduced_positivity θ).2.2.2.2.2.2.1

private lemma reduced_s_pos (θ : ImmuneParams) : 0 < θ.toReducedParams.s :=
  (reduced_positivity θ).2.2.2.2.2.2.2.1

private lemma reduced_t_pos (θ : ImmuneParams) : 0 < θ.toReducedParams.t :=
  (reduced_positivity θ).2.2.2.2.2.2.2.2.1

lemma isSafeImmuneState_of_nonneg (θ : ImmuneParams) {x : Fin 4 → ℝ}
    (hx : ∀ i : Fin 4, 0 ≤ x i) : IsSafeImmuneState θ x := by
  rw [isSafeImmuneState_iff]
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have hmum := θ.mu_m_pos; have hkmp := θ.k_mp_pos.le
  obtain ⟨hg, ho, hk, hl, hm, hn, _, _, _, hw⟩ := reduced_positivity θ
  exact ⟨by positivity, by positivity, by positivity⟩

lemma isOpen_isSafeImmuneState (θ : ImmuneParams) :
    IsOpen {x : Fin 4 → ℝ | IsSafeImmuneState θ x} := by
  have hc0 : Continuous fun x : Fin 4 → ℝ ↦ θ.mu_m + θ.k_mp * x 0 := by fun_prop
  have hc1 : Continuous fun x : Fin 4 → ℝ ↦
      θ.toReducedParams.k * x 0 + θ.toReducedParams.l * x 1 +
        θ.toReducedParams.m * x 2 + θ.toReducedParams.n * x 3 ^ 2 +
        θ.toReducedParams.o := by fun_prop
  have hc2 : Continuous fun x : Fin 4 → ℝ ↦
      θ.toReducedParams.g * x 1 + θ.toReducedParams.w * x 2 + x 3 ^ 2 +
        θ.toReducedParams.g := by fun_prop
  have hset : {x : Fin 4 → ℝ | IsSafeImmuneState θ x} =
      ((fun x ↦ θ.mu_m + θ.k_mp * x 0) ⁻¹' {y : ℝ | y ≠ 0} ∩
        (fun x ↦ θ.toReducedParams.k * x 0 + θ.toReducedParams.l * x 1 +
          θ.toReducedParams.m * x 2 + θ.toReducedParams.n * x 3 ^ 2 +
          θ.toReducedParams.o) ⁻¹' {y : ℝ | y ≠ 0}) ∩
      (fun x ↦ θ.toReducedParams.g * x 1 + θ.toReducedParams.w * x 2 +
        x 3 ^ 2 + θ.toReducedParams.g) ⁻¹' {y : ℝ | y ≠ 0} := by
    ext x; simp [isSafeImmuneState_iff, and_assoc]
  rw [hset]
  exact (((isOpen_ne (x := (0 : ℝ))).preimage hc0).inter
    ((isOpen_ne (x := (0 : ℝ))).preimage hc1)).inter
    ((isOpen_ne (x := (0 : ℝ))).preimage hc2)

lemma immuneVectorField_eq_reduced_of_safe (θ : ImmuneParams) {x : Fin 4 → ℝ}
    (hsafe : IsSafeImmuneState θ x) (u : Fin 2 → ℝ) (i : Fin 4) :
    immuneVectorField θ x u i =
      reducedImmuneDrift θ.toReducedParams x i + immuneControlMatrix u i := by
  rw [isSafeImmuneState_iff] at hsafe
  obtain ⟨hd0, hd1, hd2⟩ := hsafe
  have hc_inf := θ.c_inf_pos
  have hden_ca : θ.c_inf ^ 2 + x 3 ^ 2 ≠ 0 := by positivity
  match i with
  | 0 =>
    rw [immuneVectorField_zero_eq, hillInhibition_eq_reduced, reducedImmuneDrift_zero,
      immuneControlMatrix_zero, θ.toReducedParams_a, θ.toReducedParams_b, θ.toReducedParams_c,
      θ.toReducedParams_d, θ.toReducedParams_e, θ.toReducedParams_z, θ.toReducedParams_g,
      add_zero]
    field_simp [hden_ca, hd0]
  | 1 =>
    rw [immuneVectorField_one_eq, immuneR_apply, hillInhibition_eq_reduced, reducedImmuneDrift_one,
      immuneControlMatrix_one]
    have hden_a : θ.mu_nr + θ.c_inf ^ 2 * (θ.k_np * x 0 + θ.k_nn * x 1 + θ.k_nd * x 2) /
        (θ.c_inf ^ 2 + x 3 ^ 2) ≠ 0 := fun h0 ↦ hd1 <| by
      rw [θ.toReducedParams_k, θ.toReducedParams_l, θ.toReducedParams_m, θ.toReducedParams_n,
        θ.toReducedParams_o]
      have hmul := congrArg (fun r ↦ r * (θ.c_inf ^ 2 + x 3 ^ 2)) h0
      field_simp [hden_ca] at hmul; linarith
    rw [θ.toReducedParams_k, θ.toReducedParams_l, θ.toReducedParams_m, θ.toReducedParams_n,
      θ.toReducedParams_o] at hd1
    rw [θ.toReducedParams_h, θ.toReducedParams_i, θ.toReducedParams_j, θ.toReducedParams_k,
      θ.toReducedParams_l, θ.toReducedParams_m, θ.toReducedParams_n, θ.toReducedParams_o,
      θ.toReducedParams_p]
    field_simp [hden_ca, hden_a, hd1]; ring
  | 2 =>
    rw [immuneVectorField_two_eq, hillInhibition_eq_reduced, reducedImmuneDrift_two,
      immuneControlMatrix_two, add_zero, θ.toReducedParams_q, θ.toReducedParams_r,
      θ.toReducedParams_s, θ.toReducedParams_t, θ.toReducedParams_mu_d]
    have hden_a : θ.x_dn ^ 6 + (θ.c_inf ^ 2 * x 1 / (θ.c_inf ^ 2 + x 3 ^ 2)) ^ 6 ≠ 0 := by
      have := θ.x_dn_pos; positivity
    have hden_b : (θ.c_inf ^ 2 * θ.x_dn + θ.x_dn * x 3 ^ 2) ^ 6 + θ.c_inf ^ 12 * x 1 ^ 6 ≠ 0 := by
      have := θ.x_dn_pos; positivity
    field_simp [hden_ca, hden_a, hden_b]
  | 3 =>
    rw [immuneVectorField_three_eq, hillInhibition_eq_reduced, reducedImmuneDrift_three,
      immuneControlMatrix_three]
    have hden_a : 1 + θ.c_inf ^ 2 * (x 1 + θ.k_cnd * x 2) / (θ.c_inf ^ 2 + x 3 ^ 2) ≠ 0 :=
      fun h0 ↦ hd2 <| by
        rw [θ.toReducedParams_g, θ.toReducedParams_w]
        have hmul := congrArg (fun r ↦ r * (θ.c_inf ^ 2 + x 3 ^ 2)) h0
        field_simp [hden_ca] at hmul; linarith
    rw [θ.toReducedParams_g, θ.toReducedParams_w] at hd2
    rw [θ.toReducedParams_u, θ.toReducedParams_v, θ.toReducedParams_g, θ.toReducedParams_w,
      θ.toReducedParams_s_c, θ.toReducedParams_mu_c]
    field_simp [hden_ca, hden_a, hd2]; ring

/-- Coordinate projection functional `x ↦ x i` on `Fin 4 → ℝ`. -/
def proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

@[simp]
lemma proj4_apply (i : Fin 4) (x : Fin 4 → ℝ) : proj4 i x = x i := by rfl

lemma hasFDerivAt_coord4 (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i) (proj4 i) x :=
  hasFDerivAt_apply i x

private lemma hasFDerivAt_fun_div' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {num den : E → ℝ} {dnum dden : E →L[ℝ] ℝ} {x : E}
    (hnum : HasFDerivAt num dnum x) (hden : HasFDerivAt den dden x) (hden0 : den x ≠ 0) :
    HasFDerivAt (fun y ↦ num y / den y)
      ((den x)⁻¹ • dnum - (num x / (den x ^ 2)) • dden) x := by
  have hinv : HasFDerivAt (fun y ↦ (den y)⁻¹) ((-(den x ^ 2)⁻¹) • dden) x :=
    (hasDerivAt_inv hden0).comp_hasFDerivAt x hden
  have heq : (fun y ↦ num y / den y) = fun y ↦ num y * (den y)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq]; convert hnum.mul hinv using 1
  ext v; simp [smul_apply]; field_simp [hden0]; ring

/-- Exact Fréchet derivative of the `i`-th component of `reducedImmuneDrift θ.toReducedParams`
at `x : Fin 4 → ℝ`. -/
def reducedDriftFDeriv (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ
  | 0 =>
    let ρ := θ.toReducedParams
    let P := x 0; let N := x 1; let Ca := x 3
    let Δ₁ := ρ.g + Ca ^ 2
    (ρ.a - 2 * ρ.b * P - ρ.c / (ρ.d + ρ.e * P) + ρ.c * ρ.e * P / (ρ.d + ρ.e * P) ^ 2 -
      ρ.z * N / Δ₁) • proj4 0 -
      (ρ.z * P / Δ₁) • proj4 1 +
      (2 * ρ.z * P * N * Ca / Δ₁ ^ 2) • proj4 3
  | 1 =>
    let ρ := θ.toReducedParams
    let P := x 0; let N := x 1; let D := x 2; let Ca := x 3
    let Δ₂ := ρ.n * Ca ^ 2 + ρ.k * P + ρ.l * N + ρ.m * D + ρ.o
    (ρ.h * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2) • proj4 0 +
      (ρ.i * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2 - ρ.p) • proj4 1 +
      (ρ.j * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2) • proj4 2 -
      (2 * ρ.n * Ca * (ρ.h * P + ρ.i * N + ρ.j * D) / Δ₂ ^ 2) • proj4 3
  | 2 =>
    let ρ := θ.toReducedParams
    let N := x 1; let Ca := x 3
    let Δ₃ := (ρ.s * Ca ^ 2 + ρ.r) ^ 6 + ρ.t * N ^ 6
    (6 * ρ.q * (ρ.r + ρ.s * Ca ^ 2) ^ 6 * N ^ 5 / Δ₃ ^ 2) • proj4 1 -
      ρ.mu_d • proj4 2 -
      (12 * ρ.q * ρ.s * N ^ 6 * (ρ.s * Ca ^ 2 + ρ.r) ^ 5 * Ca / Δ₃ ^ 2) • proj4 3
  | 3 =>
    let ρ := θ.toReducedParams
    let N := x 1; let D := x 2; let Ca := x 3
    let Δ₄ := ρ.g * N + ρ.w * D + Ca ^ 2 + ρ.g
    (ρ.u * (ρ.g + Ca ^ 2) / Δ₄ ^ 2) • proj4 1 +
      (ρ.v * (ρ.g + Ca ^ 2) / Δ₄ ^ 2) • proj4 2 +
      (-2 * (ρ.u * N + ρ.v * D) * Ca / Δ₄ ^ 2 - ρ.mu_c) • proj4 3

lemma reducedDriftFDeriv_zero (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    reducedDriftFDeriv θ x 0 =
      let ρ := θ.toReducedParams
      (ρ.a - 2 * ρ.b * x 0 - ρ.c / (ρ.d + ρ.e * x 0) +
        ρ.c * ρ.e * x 0 / (ρ.d + ρ.e * x 0) ^ 2 -
        ρ.z * x 1 / (ρ.g + x 3 ^ 2)) • proj4 0 -
      (ρ.z * x 0 / (ρ.g + x 3 ^ 2)) • proj4 1 +
      (2 * ρ.z * x 0 * x 1 * x 3 / (ρ.g + x 3 ^ 2) ^ 2) • proj4 3 := by rfl

lemma reducedDriftFDeriv_one (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    reducedDriftFDeriv θ x 1 =
      let ρ := θ.toReducedParams
      let Δ₂ := ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o
      (ρ.h * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2) • proj4 0 +
      (ρ.i * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2 - ρ.p) • proj4 1 +
      (ρ.j * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2) • proj4 2 -
      (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) / Δ₂ ^ 2) • proj4 3 := by rfl

lemma reducedDriftFDeriv_two (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    reducedDriftFDeriv θ x 2 =
      let ρ := θ.toReducedParams
      let Δ₃ := (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6
      (6 * ρ.q * (ρ.r + ρ.s * x 3 ^ 2) ^ 6 * x 1 ^ 5 / Δ₃ ^ 2) • proj4 1 -
      ρ.mu_d • proj4 2 -
      (12 * ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 / Δ₃ ^ 2) • proj4 3 := by rfl

lemma reducedDriftFDeriv_three (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    reducedDriftFDeriv θ x 3 =
      let ρ := θ.toReducedParams
      let Δ₄ := ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g
      (ρ.u * (ρ.g + x 3 ^ 2) / Δ₄ ^ 2) • proj4 1 +
      (ρ.v * (ρ.g + x 3 ^ 2) / Δ₄ ^ 2) • proj4 2 +
      (-2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / Δ₄ ^ 2 - ρ.mu_c) • proj4 3 := by rfl

lemma hasFDerivAt_reducedDrift (θ : ImmuneParams) {x : Fin 4 → ℝ}
    (hsafe : IsSafeImmuneState θ x) (i : Fin 4) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y i)
      (reducedDriftFDeriv θ x i) x := by
  rw [isSafeImmuneState_iff] at hsafe
  obtain ⟨hd0, hd1, hd2⟩ := hsafe
  set ρ := θ.toReducedParams
  have hd0' : ρ.d + ρ.e * x 0 ≠ 0 := by
    dsimp only [ρ]; rw [θ.toReducedParams_d, θ.toReducedParams_e]; exact hd0
  have h0 := hasFDerivAt_coord4 0 x; have h1 := hasFDerivAt_coord4 1 x
  have h2 := hasFDerivAt_coord4 2 x; have h3 := hasFDerivAt_coord4 3 x
  have hg_pos' := reduced_g_pos θ
  have hr_pos' := reduced_r_pos θ
  have hs_pos' := reduced_s_pos θ
  have ht_pos' := reduced_t_pos θ
  have hΔ₁ : ρ.g + x 3 ^ 2 ≠ 0 := by positivity
  have hΔ₃ : (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6 ≠ 0 := by
    have : 0 < ρ.s * x 3 ^ 2 + ρ.r := by positivity
    positivity
  have hCa2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 3 ^ 2) ((2 * x 3) • proj4 3) x := by
    simpa [Nat.add_sub_cancel] using h3.pow 2
  match i with
  | 0 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y 0) = fun y ↦
        ρ.a * y 0 - ρ.b * y 0 ^ 2 - ρ.c * y 0 / (ρ.d + ρ.e * y 0) -
          (ρ.z * y 0 * y 1) / (ρ.g + y 3 ^ 2) := by
      ext y; rw [reducedImmuneDrift_zero]; dsimp only [ρ]; ring
    rw [hfn]
    have hb : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ρ.b * y 0 ^ 2) ((2 * ρ.b * x 0) • proj4 0) x := by
      convert (h0.pow 2).const_mul ρ.b using 1; ext v; simp; ring
    have hc_quot : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ρ.c * y 0 / (ρ.d + ρ.e * y 0))
        ((ρ.c / (ρ.d + ρ.e * x 0) - ρ.c * ρ.e * x 0 / (ρ.d + ρ.e * x 0) ^ 2) • proj4 0) x := by
      refine (hasFDerivAt_fun_div' (h0.const_mul ρ.c) ((h0.const_mul ρ.e).const_add ρ.d)
        hd0').congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, smul_apply, smul_eq_mul, proj4_apply]; ring
    have hz_quot : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ρ.z * y 0 * y 1 / (ρ.g + y 3 ^ 2))
        ((ρ.z * x 1 / (ρ.g + x 3 ^ 2)) • proj4 0 + (ρ.z * x 0 / (ρ.g + x 3 ^ 2)) • proj4 1 -
          (2 * ρ.z * x 0 * x 1 * x 3 / (ρ.g + x 3 ^ 2) ^ 2) • proj4 3) x := by
      refine (hasFDerivAt_fun_div' ((h0.const_mul ρ.z).mul h1) (hCa2.const_add ρ.g)
        hΔ₁).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj4_apply, Pi.mul_apply]; ring
    refine ((((h0.const_mul ρ.a).sub hb).sub hc_quot).sub hz_quot).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [reducedDriftFDeriv_zero, sub_apply, add_apply, smul_apply, smul_eq_mul, proj4_apply]
    dsimp only [ρ]; ring
  | 1 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y 1) = fun y ↦
        (ρ.h * y 0 + ρ.i * y 1 + ρ.j * y 2) /
          (ρ.k * y 0 + ρ.l * y 1 + ρ.m * y 2 + ρ.n * y 3 ^ 2 + ρ.o) - ρ.p * y 1 := by
      ext y; rw [reducedImmuneDrift_one]
    rw [hfn]
    have hnum := ((h0.const_mul ρ.h).add (h1.const_mul ρ.i)).add (h2.const_mul ρ.j)
    have hden := ((((h0.const_mul ρ.k).add (h1.const_mul ρ.l)).add (h2.const_mul ρ.m)).add
      (hCa2.const_mul ρ.n)).add_const ρ.o
    have hd1' : ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o ≠ 0 := hd1
    have hq := (hasFDerivAt_fun_div' hnum hden hd1').sub (h1.const_mul ρ.p)
    refine hq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [reducedDriftFDeriv_one, sub_apply, add_apply, smul_apply, smul_eq_mul, proj4_apply]
    have hhi1 : ρ.h * ρ.l = ρ.i * ρ.k := by
      dsimp only [ρ]
      rw [θ.toReducedParams_h, θ.toReducedParams_l, θ.toReducedParams_i, θ.toReducedParams_k]; ring
    have hhi2 : ρ.h * ρ.m = ρ.j * ρ.k := by
      dsimp only [ρ]
      rw [θ.toReducedParams_h, θ.toReducedParams_m, θ.toReducedParams_j, θ.toReducedParams_k]; ring
    have hhi3 : ρ.i * ρ.m = ρ.j * ρ.l := by
      dsimp only [ρ]
      rw [θ.toReducedParams_i, θ.toReducedParams_m, θ.toReducedParams_j, θ.toReducedParams_l]; ring
    have heq_den : ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o =
        ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o := by ring
    have hd1'' : ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o ≠ 0 :=
      heq_den ▸ hd1'
    dsimp only [Pi.add_apply]
    rw [heq_den]
    dsimp only [ρ] at hd1'' hhi1 hhi2 hhi3 ⊢
    field_simp [hd1'']
    linear_combination
      (v 0 * x 1 - v 1 * x 0) * hhi1 +
      (v 0 * x 2 - v 2 * x 0) * hhi2 +
      (v 1 * x 2 - v 2 * x 1) * hhi3
  | 2 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y 2) = fun y ↦
        ρ.q * y 1 ^ 6 / ((ρ.r + ρ.s * y 3 ^ 2) ^ 6 + ρ.t * y 1 ^ 6) - ρ.mu_d * y 2 := by
      ext y; rw [reducedImmuneDrift_two]
    rw [hfn]
    have hN6 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1 ^ 6) ((6 * x 1 ^ 5) • proj4 1) x := by
      simpa using h1.pow 6
    have hB6 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (ρ.r + ρ.s * y 3 ^ 2) ^ 6)
        ((12 * ρ.s * (ρ.r + ρ.s * x 3 ^ 2) ^ 5 * x 3) • proj4 3) x := by
      convert ((hCa2.const_mul ρ.s).const_add ρ.r).pow 6 using 1; ext v; simp; ring
    have hΔ₃' : (ρ.r + ρ.s * x 3 ^ 2) ^ 6 + ρ.t * x 1 ^ 6 ≠ 0 := by
      convert hΔ₃ using 2; ring
    have hq := (hasFDerivAt_fun_div' (hN6.const_mul ρ.q) (hB6.add (hN6.const_mul ρ.t)) hΔ₃').sub
      (h2.const_mul ρ.mu_d)
    refine hq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [reducedDriftFDeriv_two, sub_apply, smul_apply, add_apply, smul_eq_mul, proj4_apply]
    have hcomm : (ρ.r + ρ.s * x 3 ^ 2) ^ 6 + ρ.t * x 1 ^ 6 =
        (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6 := by ring
    dsimp only [Pi.add_apply]
    rw [hcomm, add_comm ρ.r (ρ.s * x 3 ^ 2)]
    dsimp only [ρ] at hΔ₃ ⊢
    field_simp [hΔ₃]; ring
  | 3 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y 3) = fun y ↦
        ρ.s_c + (ρ.u * y 1 + ρ.v * y 2) / (ρ.g + y 3 ^ 2 + ρ.g * y 1 + ρ.w * y 2) -
          ρ.mu_c * y 3 := by
      ext y; rw [reducedImmuneDrift_three]
    rw [hfn]
    have hnum := (h1.const_mul ρ.u).add (h2.const_mul ρ.v)
    have hden := (((hCa2.const_add ρ.g).add (h1.const_mul ρ.g)).add (h2.const_mul ρ.w))
    have hd2' : ρ.g + x 3 ^ 2 + ρ.g * x 1 + ρ.w * x 2 ≠ 0 := by
      have : ρ.g + x 3 ^ 2 + ρ.g * x 1 + ρ.w * x 2 =
          ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g := by ring
      rw [this]; exact hd2
    have hq := ((hasFDerivAt_fun_div' hnum hden hd2').const_add ρ.s_c).sub (h3.const_mul ρ.mu_c)
    have hvg : ρ.v * ρ.g = ρ.u * ρ.w := by
      dsimp only [ρ]
      rw [θ.toReducedParams_v, θ.toReducedParams_g, θ.toReducedParams_u, θ.toReducedParams_w]; ring
    refine hq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [reducedDriftFDeriv_three, sub_apply, add_apply, smul_apply, smul_eq_mul, proj4_apply]
    have hcomm : ρ.g + x 3 ^ 2 + ρ.g * x 1 + ρ.w * x 2 =
        ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g := by ring
    dsimp only [Pi.add_apply]
    rw [hcomm]
    dsimp only [ρ] at hd2 hvg ⊢
    field_simp [hd2]
    linear_combination (v 2 * x 1 - v 1 * x 2) * hvg

lemma continuousOn_reducedDrift_safe (θ : ImmuneParams) (i : Fin 4) :
    ContinuousOn (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift θ.toReducedParams y i)
      {y : Fin 4 → ℝ | IsSafeImmuneState θ y} := by
  set ρ := θ.toReducedParams
  have hg_pos' := reduced_g_pos θ
  have hr_pos' := reduced_r_pos θ
  have hs_pos' := reduced_s_pos θ
  have ht_pos' := reduced_t_pos θ
  have hc : ∀ j : Fin 4, ContinuousOn (fun y : Fin 4 → ℝ ↦ y j)
      {y : Fin 4 → ℝ | IsSafeImmuneState θ y} := fun j ↦ (continuous_apply j).continuousOn
  match i with
  | 0 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift ρ y 0) = fun y ↦
        ρ.a * y 0 - ρ.b * y 0 ^ 2 - ρ.c * y 0 / (ρ.d + ρ.e * y 0) -
          ρ.z / (ρ.g + y 3 ^ 2) * y 0 * y 1 := by
      ext y; rw [reducedImmuneDrift_zero]
    rw [hfn]
    refine (((((hc 0).const_mul ρ.a).sub (((hc 0).pow 2).const_mul ρ.b)).sub
      (((hc 0).const_mul ρ.c).div (continuousOn_const.add ((hc 0).const_mul ρ.e))
        fun y hy ↦ by
          change IsSafeImmuneState θ y at hy
          rw [isSafeImmuneState_iff] at hy
          dsimp only [ρ]; rw [θ.toReducedParams_d, θ.toReducedParams_e]; exact hy.1)).sub
      (((continuousOn_const.div (continuousOn_const.add ((hc 3).pow 2))
        fun y _ ↦ by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity).mul (hc 0)).mul
        (hc 1)))
  | 1 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift ρ y 1) = fun y ↦
        (ρ.h * y 0 + ρ.i * y 1 + ρ.j * y 2) /
          (ρ.k * y 0 + ρ.l * y 1 + ρ.m * y 2 + ρ.n * y 3 ^ 2 + ρ.o) - ρ.p * y 1 := by
      ext y; rw [reducedImmuneDrift_one]
    rw [hfn]
    exact ((((((hc 0).const_mul ρ.h).add ((hc 1).const_mul ρ.i)).add
      ((hc 2).const_mul ρ.j)).div
      ((((((hc 0).const_mul ρ.k).add ((hc 1).const_mul ρ.l)).add ((hc 2).const_mul ρ.m)).add
        (((hc 3).pow 2).const_mul ρ.n)).add continuousOn_const)
      fun y hy ↦ by
        change IsSafeImmuneState θ y at hy
        rw [isSafeImmuneState_iff] at hy
        exact hy.2.1).sub ((hc 1).const_mul ρ.p))
  | 2 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift ρ y 2) = fun y ↦
        ρ.q * y 1 ^ 6 / ((ρ.r + ρ.s * y 3 ^ 2) ^ 6 + ρ.t * y 1 ^ 6) - ρ.mu_d * y 2 := by
      ext y; rw [reducedImmuneDrift_two]
    rw [hfn]
    exact (((((hc 1).pow 6).const_mul ρ.q).div
      (((continuousOn_const.add (((hc 3).pow 2).const_mul ρ.s)).pow 6).add
        (((hc 1).pow 6).const_mul ρ.t))
      fun y _ ↦ by
        dsimp only [Pi.add_apply, Pi.pow_apply]
        have hpos : 0 < ρ.r + ρ.s * y 3 ^ 2 := by positivity
        positivity).sub
      ((hc 2).const_mul ρ.mu_d))
  | 3 =>
    have hfn : (fun y : Fin 4 → ℝ ↦ reducedImmuneDrift ρ y 3) = fun y ↦
        ρ.s_c + (ρ.u * y 1 + ρ.v * y 2) / (ρ.g + y 3 ^ 2 + ρ.g * y 1 + ρ.w * y 2) -
          ρ.mu_c * y 3 := by
      ext y; rw [reducedImmuneDrift_three]
    rw [hfn]
    exact ((continuousOn_const.add
      ((((hc 1).const_mul ρ.u).add ((hc 2).const_mul ρ.v)).div
        (((continuousOn_const.add ((hc 3).pow 2)).add ((hc 1).const_mul ρ.g)).add
          ((hc 2).const_mul ρ.w))
        fun y hy ↦ by
          change IsSafeImmuneState θ y at hy
          rw [isSafeImmuneState_iff] at hy
          dsimp only [Pi.add_apply, Pi.pow_apply]
          intro heq; apply hy.2.2; dsimp only [ρ] at heq; linarith)).sub
      ((hc 3).const_mul ρ.mu_c))

lemma continuousOn_reducedDriftFDeriv_safe (θ : ImmuneParams) (i : Fin 4) :
    ContinuousOn (fun y : Fin 4 → ℝ ↦ reducedDriftFDeriv θ y i)
      {y : Fin 4 → ℝ | IsSafeImmuneState θ y} := by
  set ρ := θ.toReducedParams
  have hg_pos' := reduced_g_pos θ
  have hr_pos' := reduced_r_pos θ
  have hs_pos' := reduced_s_pos θ
  have ht_pos' := reduced_t_pos θ
  let S : Set (Fin 4 → ℝ) := {y : Fin 4 → ℝ | IsSafeImmuneState θ y}
  have hc : ∀ j : Fin 4, ContinuousOn (fun y : Fin 4 → ℝ ↦ y j) S := fun j ↦
    (continuous_apply j).continuousOn
  have hsmul : ∀ {f : (Fin 4 → ℝ) → ℝ} (j : Fin 4),
      ContinuousOn f S → ContinuousOn (fun y ↦ f y • proj4 j) S := fun _ hf ↦
    hf.smul continuousOn_const
  have hc0d : ContinuousOn (fun y : Fin 4 → ℝ ↦ ρ.d + ρ.e * y 0) S :=
    continuousOn_const.add ((hc 0).const_mul ρ.e)
  have hcΔ₁ : ContinuousOn (fun y : Fin 4 → ℝ ↦ ρ.g + y 3 ^ 2) S :=
    continuousOn_const.add ((hc 3).pow 2)
  have hcΔ₂ : ContinuousOn (fun y : Fin 4 → ℝ ↦
      ρ.n * y 3 ^ 2 + ρ.k * y 0 + ρ.l * y 1 + ρ.m * y 2 + ρ.o) S :=
    ((((((hc 3).pow 2).const_mul ρ.n).add ((hc 0).const_mul ρ.k)).add
      ((hc 1).const_mul ρ.l)).add ((hc 2).const_mul ρ.m)).add continuousOn_const
  have hcΔ₃ : ContinuousOn (fun y : Fin 4 → ℝ ↦
      (ρ.s * y 3 ^ 2 + ρ.r) ^ 6 + ρ.t * y 1 ^ 6) S :=
    (((((hc 3).pow 2).const_mul ρ.s).add continuousOn_const).pow 6).add
      (((hc 1).pow 6).const_mul ρ.t)
  have hcΔ₄ : ContinuousOn (fun y : Fin 4 → ℝ ↦
      ρ.g * y 1 + ρ.w * y 2 + y 3 ^ 2 + ρ.g) S :=
    ((((hc 1).const_mul ρ.g).add ((hc 2).const_mul ρ.w)).add ((hc 3).pow 2)).add
      continuousOn_const
  have h0d_ne : ∀ y ∈ S, ρ.d + ρ.e * y 0 ≠ 0 := fun y hy ↦ by
    change IsSafeImmuneState θ y at hy
    rw [isSafeImmuneState_iff] at hy
    dsimp only [ρ]; rw [θ.toReducedParams_d, θ.toReducedParams_e]; exact hy.1
  have hΔ₁_ne : ∀ y ∈ S, ρ.g + y 3 ^ 2 ≠ 0 := fun y _ ↦ by positivity
  have hΔ₂_ne : ∀ y ∈ S,
      ρ.n * y 3 ^ 2 + ρ.k * y 0 + ρ.l * y 1 + ρ.m * y 2 + ρ.o ≠ 0 := fun y hy ↦ by
    change IsSafeImmuneState θ y at hy
    rw [isSafeImmuneState_iff] at hy
    intro heq; apply hy.2.1; dsimp only [ρ] at heq; linarith
  have hΔ₃_ne : ∀ y ∈ S, (ρ.s * y 3 ^ 2 + ρ.r) ^ 6 + ρ.t * y 1 ^ 6 ≠ 0 := fun y _ ↦ by
    have : 0 < ρ.s * y 3 ^ 2 + ρ.r := by positivity
    positivity
  have hΔ₄_ne : ∀ y ∈ S, ρ.g * y 1 + ρ.w * y 2 + y 3 ^ 2 + ρ.g ≠ 0 := fun y hy ↦ by
    change IsSafeImmuneState θ y at hy
    rw [isSafeImmuneState_iff] at hy; exact hy.2.2
  match i with
  | 0 =>
    simp_rw [reducedDriftFDeriv_zero]
    refine ((hsmul 0 ?_).sub (hsmul 1 ?_)).add (hsmul 3 ?_)
    · have hfn : ContinuousOn (fun y : Fin 4 → ℝ ↦
          ρ.a - 2 * ρ.b * y 0 - ρ.c / (ρ.d + ρ.e * y 0) +
            ρ.c * ρ.e * y 0 / (ρ.d + ρ.e * y 0) ^ 2 - ρ.z * y 1 / (ρ.g + y 3 ^ 2)) S :=
        (((continuousOn_const.sub ((hc 0).const_mul (2 * ρ.b))).sub
          (continuousOn_const.div hc0d h0d_ne)).add
          (((hc 0).const_mul (ρ.c * ρ.e)).div (hc0d.pow 2)
            fun y hy ↦ pow_ne_zero 2 (h0d_ne y hy))).sub
          (((hc 1).const_mul ρ.z).div hcΔ₁ hΔ₁_ne)
      exact hfn.congr fun y _ ↦ by dsimp only [ρ]
    · exact ((hc 0).const_mul ρ.z).div hcΔ₁ hΔ₁_ne
    · have hfn : ContinuousOn (fun y : Fin 4 → ℝ ↦
          2 * ρ.z * y 0 * y 1 * y 3 / (ρ.g + y 3 ^ 2) ^ 2) S :=
        (((((hc 0).const_mul (2 * ρ.z)).mul (hc 1)).mul (hc 3)).div
          (hcΔ₁.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₁_ne y hy))
      exact hfn.congr fun y _ ↦ by dsimp only [ρ]
  | 1 =>
    simp_rw [reducedDriftFDeriv_one]
    have hnum2 : ContinuousOn (fun y : Fin 4 → ℝ ↦ ρ.n * y 3 ^ 2 + ρ.o) S :=
      (((hc 3).pow 2).const_mul ρ.n).add continuousOn_const
    refine (((hsmul 0 ?_).add (hsmul 1 ?_)).add (hsmul 2 ?_)).sub (hsmul 3 ?_)
    · exact (hnum2.const_mul ρ.h).div (hcΔ₂.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₂_ne y hy)
    · exact ((hnum2.const_mul ρ.i).div (hcΔ₂.pow 2)
        fun y hy ↦ pow_ne_zero 2 (hΔ₂_ne y hy)).sub continuousOn_const
    · exact (hnum2.const_mul ρ.j).div (hcΔ₂.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₂_ne y hy)
    · have hfn : ContinuousOn (fun y : Fin 4 → ℝ ↦
          2 * ρ.n * y 3 * (ρ.h * y 0 + ρ.i * y 1 + ρ.j * y 2) /
            (ρ.n * y 3 ^ 2 + ρ.k * y 0 + ρ.l * y 1 + ρ.m * y 2 + ρ.o) ^ 2) S :=
        (((hc 3).const_mul (2 * ρ.n)).mul
          ((((hc 0).const_mul ρ.h).add ((hc 1).const_mul ρ.i)).add
            ((hc 2).const_mul ρ.j))).div
          (hcΔ₂.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₂_ne y hy)
      exact hfn.congr fun y _ ↦ by dsimp only [ρ]
  | 2 =>
    simp_rw [reducedDriftFDeriv_two]
    refine ((hsmul 1 ?_).sub continuousOn_const).sub (hsmul 3 ?_)
    · have hfn : ContinuousOn (fun y : Fin 4 → ℝ ↦
          6 * ρ.q * (ρ.r + ρ.s * y 3 ^ 2) ^ 6 * y 1 ^ 5 /
            ((ρ.s * y 3 ^ 2 + ρ.r) ^ 6 + ρ.t * y 1 ^ 6) ^ 2) S :=
        ((((continuousOn_const.add (((hc 3).pow 2).const_mul ρ.s)).pow 6).const_mul
          (6 * ρ.q)).mul ((hc 1).pow 5)).div (hcΔ₃.pow 2)
          fun y hy ↦ pow_ne_zero 2 (hΔ₃_ne y hy)
      exact hfn.congr fun y _ ↦ by dsimp only [ρ]
    · have hfn : ContinuousOn (fun y : Fin 4 → ℝ ↦
          12 * ρ.q * ρ.s * y 1 ^ 6 * (ρ.s * y 3 ^ 2 + ρ.r) ^ 5 * y 3 /
            ((ρ.s * y 3 ^ 2 + ρ.r) ^ 6 + ρ.t * y 1 ^ 6) ^ 2) S :=
        (((((hc 1).pow 6).const_mul (12 * ρ.q * ρ.s)).mul
          (((((hc 3).pow 2).const_mul ρ.s).add continuousOn_const).pow 5)).mul (hc 3)).div
          (hcΔ₃.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₃_ne y hy)
      exact hfn.congr fun y _ ↦ by dsimp only [ρ]
  | 3 =>
    simp_rw [reducedDriftFDeriv_three]
    have hnum4 : ContinuousOn (fun y : Fin 4 → ℝ ↦ ρ.g + y 3 ^ 2) S :=
      continuousOn_const.add ((hc 3).pow 2)
    refine ((hsmul 1 ?_).add (hsmul 2 ?_)).add (hsmul 3 ?_)
    · exact (hnum4.const_mul ρ.u).div (hcΔ₄.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₄_ne y hy)
    · exact (hnum4.const_mul ρ.v).div (hcΔ₄.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₄_ne y hy)
    · exact ((((((hc 1).const_mul ρ.u).add ((hc 2).const_mul ρ.v)).const_mul (-2)).mul
        (hc 3)).div (hcΔ₄.pow 2) fun y hy ↦ pow_ne_zero 2 (hΔ₄_ne y hy)).sub
        continuousOn_const

end Papers.arxiv_1610_06655
