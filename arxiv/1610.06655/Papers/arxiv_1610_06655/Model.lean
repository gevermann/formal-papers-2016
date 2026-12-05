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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Four-State Immune Response ODE Model and Positive-Octant Invariance

Formalization of the four-state acute inflammatory response ODE system with pro- and
anti-inflammatory therapeutic control inputs, its algebraically rearranged rational form, the
baseline and virtual-patient parameter specializations, the pathogen-free healthy equilibrium,
and forward invariance of the non-negative octant.

## Main declarations

- `Papers.«arxiv-1610.06655».ImmuneParams`: positive biological rate constants of the four-state
  immune response ODE system (`P`, `N`, `D`, `C_a`).
- `Papers.«arxiv-1610.06655».ReducedParams`,
  `Papers.«arxiv-1610.06655».ImmuneParams.toReducedParams`: the 23 algebraically grouped
  parameters `(a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, z)`.
- `Papers.«arxiv-1610.06655».baselinePatientParams`,
  `Papers.«arxiv-1610.06655».patient1Params`,
  `Papers.«arxiv-1610.06655».patient2Params`,
  `Papers.«arxiv-1610.06655».patient1InitState`,
  `Papers.«arxiv-1610.06655».patient2InitState`: concrete parameter and initial-condition sets
  for the baseline patient, Virtual Patient 1 (septic death), and Virtual Patient 2 (aseptic
  death).
- `Papers.«arxiv-1610.06655».hillInhibition`, `Papers.«arxiv-1610.06655».immuneR`,
  `Papers.«arxiv-1610.06655».immuneDrift`, `Papers.«arxiv-1610.06655».immuneControlMatrix`,
  `Papers.«arxiv-1610.06655».immuneVectorField`, `Papers.«arxiv-1610.06655».reducedImmuneDrift`:
  right-hand side of the controlled ODE system in original and rearranged forms.
- `Papers.«arxiv-1610.06655».immuneVectorField_eq_reduced`: exact algebraic equivalence between
  the original ODE system and the rearranged rational system on the non-negative octant.
- `Papers.«arxiv-1610.06655».healthyEquilibrium_isEquilibrium`: pathogen-free homeostasis
  equilibrium `(0, 0, 0, s_c / μ_c)` under zero therapeutic input.
- `Papers.«arxiv-1610.06655».positiveOctant_invariant`: forward invariance of the non-negative
  octant `[0, ∞)^4` for differentiable trajectories under non-negative controls.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 2 (`\label{sec:model}`, equations `(1)`–`(4)` / `\label{eq:mod1}`–`\label{eq:mod4}`,
  lines 140–185): `ImmuneParams`, `hillInhibition`, `immuneR`, `immuneDrift`,
  `immuneControlMatrix`, `immuneVectorField`, `baselinePatientParams`, `patient1Params`,
  `patient2Params`, `healthyEquilibrium_isEquilibrium`.
- Section 3 (`\label{sec:optproblem}`, equation `(5)` / `\label{eq:simpmod}` and Table 1 /
  `\label{tab:tabpar}`, lines 211–234): `ReducedParams`, `ImmuneParams.toReducedParams`,
  `reducedImmuneDrift`, `immuneVectorField_eq_reduced`.
- Section 3.1 and Section 4 (`Assumptions 1–2`, lines 280–283 and 363–366):
  `positiveOctant_invariant`.

## Formalization notes

In Table 1 (line 230), the source prints `r = c_∞² k_{dn}` and `s = k_{dn}` instead of
`r = c_∞² x_{dn}` and `s = x_{dn}` needed for `(r + s C_a²)⁶` in equation `(5)` to match
`x_{dn}⁶ (c_∞² + C_a²)⁶` from equation `(3)`. `ImmuneParams.toReducedParams` defines
`r = c_∞² x_{dn}` and `s = x_{dn}` so that `immuneVectorField_eq_reduced` holds on `[0, ∞)^4`;
see `README.md` (`## Formalization Notes`).
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### Biological parameters and algebraically rearranged constants -/

/-- Positive biological rate constants governing the four-state acute inflammatory response
model (`P`, `N`, `D`, `C_a`). -/
@[ext]
structure ImmuneParams where
  /-- Pathogen replication rate constant `k_{pg}`. -/
  k_pg : ℝ
  /-- Pathogen carrying capacity `p_∞`. -/
  p_inf : ℝ
  /-- Macrophage pathogen-killing rate `k_{pm}`. -/
  k_pm : ℝ
  /-- Background macrophage level `s_m`. -/
  s_m : ℝ
  /-- Macrophage saturation constant `μ_m` (`k_m`). -/
  mu_m : ℝ
  /-- Pathogen-induced macrophage saturation rate `k_{mp}`. -/
  k_mp : ℝ
  /-- Phagocyte pathogen-killing rate `k_{pn}`. -/
  k_pn : ℝ
  /-- Anti-inflammatory inhibition scale `c_∞`. -/
  c_inf : ℝ
  /-- Phagocyte activation ceiling `s_{nr}`. -/
  s_nr : ℝ
  /-- Phagocyte activation half-saturation constant `μ_{nr}` (`k_{nr}`). -/
  mu_nr : ℝ
  /-- Pathogen sensitivity of phagocyte activation `k_{np}`. -/
  k_np : ℝ
  /-- Self-recruitment weight of phagocytes `k_{nn}`. -/
  k_nn : ℝ
  /-- Damage feedback weight on phagocytes `k_{nd}`. -/
  k_nd : ℝ
  /-- Phagocyte decay rate `μ_n` (`k_n`). -/
  mu_n : ℝ
  /-- Maximum tissue damage rate `k_{dn}`. -/
  k_dn : ℝ
  /-- Hill half-saturation constant for damage `x_{dn}`. -/
  x_dn : ℝ
  /-- Tissue damage recovery/decay rate `μ_d` (`k_d`). -/
  mu_d : ℝ
  /-- Background anti-inflammatory production rate `s_c`. -/
  s_c : ℝ
  /-- Anti-inflammatory activation ceiling `k_{cn}`. -/
  k_cn : ℝ
  /-- Relative damage-to-phagocyte weight in anti-inflammatory activation `k_{cnd}`. -/
  k_cnd : ℝ
  /-- Anti-inflammatory decay rate `μ_c` (`k_c`). -/
  mu_c : ℝ
  /-- Positivity of `k_{pg}`. -/
  k_pg_pos : 0 < k_pg
  /-- Positivity of `p_∞`. -/
  p_inf_pos : 0 < p_inf
  /-- Positivity of `k_{pm}`. -/
  k_pm_pos : 0 < k_pm
  /-- Positivity of `s_m`. -/
  s_m_pos : 0 < s_m
  /-- Positivity of `μ_m`. -/
  mu_m_pos : 0 < mu_m
  /-- Positivity of `k_{mp}`. -/
  k_mp_pos : 0 < k_mp
  /-- Positivity of `k_{pn}`. -/
  k_pn_pos : 0 < k_pn
  /-- Positivity of `c_∞`. -/
  c_inf_pos : 0 < c_inf
  /-- Positivity of `s_{nr}`. -/
  s_nr_pos : 0 < s_nr
  /-- Positivity of `μ_{nr}`. -/
  mu_nr_pos : 0 < mu_nr
  /-- Positivity of `k_{np}`. -/
  k_np_pos : 0 < k_np
  /-- Positivity of `k_{nn}`. -/
  k_nn_pos : 0 < k_nn
  /-- Positivity of `k_{nd}`. -/
  k_nd_pos : 0 < k_nd
  /-- Positivity of `μ_n`. -/
  mu_n_pos : 0 < mu_n
  /-- Positivity of `k_{dn}`. -/
  k_dn_pos : 0 < k_dn
  /-- Positivity of `x_{dn}`. -/
  x_dn_pos : 0 < x_dn
  /-- Positivity of `μ_d`. -/
  mu_d_pos : 0 < mu_d
  /-- Positivity of `s_c`. -/
  s_c_pos : 0 < s_c
  /-- Positivity of `k_{cn}`. -/
  k_cn_pos : 0 < k_cn
  /-- Positivity of `k_{cnd}`. -/
  k_cnd_pos : 0 < k_cnd
  /-- Positivity of `μ_c`. -/
  mu_c_pos : 0 < mu_c

/-- The 23 grouped parameters
`(a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, z)`
for the algebraically rearranged immune response ODE system. -/
@[ext]
structure ReducedParams where
  /-- Parameter `a = k_{pg}`. -/
  a : ℝ
  /-- Parameter `b = k_{pg} / p_∞`. -/
  b : ℝ
  /-- Parameter `c = k_{pm} s_m`. -/
  c : ℝ
  /-- Parameter `d = μ_m`. -/
  d : ℝ
  /-- Parameter `e = k_{mp}`. -/
  e : ℝ
  /-- Parameter `g = c_∞²`. -/
  g : ℝ
  /-- Parameter `h = c_∞² s_{nr} k_{np}`. -/
  h : ℝ
  /-- Parameter `i = c_∞² s_{nr} k_{nn}`. -/
  i : ℝ
  /-- Parameter `j = c_∞² s_{nr} k_{nd}`. -/
  j : ℝ
  /-- Parameter `k = c_∞² k_{np}`. -/
  k : ℝ
  /-- Parameter `l = c_∞² k_{nn}`. -/
  l : ℝ
  /-- Parameter `m = c_∞² k_{nd}`. -/
  m : ℝ
  /-- Parameter `n = μ_{nr}`. -/
  n : ℝ
  /-- Parameter `o = c_∞² μ_{nr}`. -/
  o : ℝ
  /-- Parameter `p = μ_n`. -/
  p : ℝ
  /-- Parameter `q = c_∞^{12} k_{dn}`. -/
  q : ℝ
  /-- Parameter `r = c_∞² x_{dn}`. -/
  r : ℝ
  /-- Parameter `s = x_{dn}`. -/
  s : ℝ
  /-- Parameter `t = c_∞^{12}`. -/
  t : ℝ
  /-- Parameter `u = c_∞² k_{cn}`. -/
  u : ℝ
  /-- Parameter `v = c_∞² k_{cn} k_{cnd}`. -/
  v : ℝ
  /-- Parameter `w = c_∞² k_{cnd}`. -/
  w : ℝ
  /-- Parameter `z = k_{pn} c_∞²`. -/
  z : ℝ
  /-- Background anti-inflammatory production `s_c`. -/
  s_c : ℝ
  /-- Tissue damage decay rate `μ_d`. -/
  mu_d : ℝ
  /-- Anti-inflammatory decay rate `μ_c`. -/
  mu_c : ℝ

/-- Algebraic parameter grouping mapping `ImmuneParams` to `ReducedParams`. -/
def ImmuneParams.toReducedParams (θ : ImmuneParams) : ReducedParams where
  a := θ.k_pg
  b := θ.k_pg / θ.p_inf
  c := θ.k_pm * θ.s_m
  d := θ.mu_m
  e := θ.k_mp
  g := θ.c_inf ^ 2
  h := θ.c_inf ^ 2 * θ.s_nr * θ.k_np
  i := θ.c_inf ^ 2 * θ.s_nr * θ.k_nn
  j := θ.c_inf ^ 2 * θ.s_nr * θ.k_nd
  k := θ.c_inf ^ 2 * θ.k_np
  l := θ.c_inf ^ 2 * θ.k_nn
  m := θ.c_inf ^ 2 * θ.k_nd
  n := θ.mu_nr
  o := θ.c_inf ^ 2 * θ.mu_nr
  p := θ.mu_n
  q := θ.c_inf ^ 12 * θ.k_dn
  r := θ.c_inf ^ 2 * θ.x_dn
  s := θ.x_dn
  t := θ.c_inf ^ 12
  u := θ.c_inf ^ 2 * θ.k_cn
  v := θ.c_inf ^ 2 * θ.k_cn * θ.k_cnd
  w := θ.c_inf ^ 2 * θ.k_cnd
  z := θ.k_pn * θ.c_inf ^ 2
  s_c := θ.s_c
  mu_d := θ.mu_d
  mu_c := θ.mu_c

lemma ImmuneParams.toReducedParams_a (θ : ImmuneParams) : θ.toReducedParams.a = θ.k_pg := by rfl
lemma ImmuneParams.toReducedParams_b (θ : ImmuneParams) :
    θ.toReducedParams.b = θ.k_pg / θ.p_inf := by rfl
lemma ImmuneParams.toReducedParams_c (θ : ImmuneParams) :
    θ.toReducedParams.c = θ.k_pm * θ.s_m := by rfl
lemma ImmuneParams.toReducedParams_d (θ : ImmuneParams) : θ.toReducedParams.d = θ.mu_m := by rfl
lemma ImmuneParams.toReducedParams_e (θ : ImmuneParams) : θ.toReducedParams.e = θ.k_mp := by rfl
lemma ImmuneParams.toReducedParams_g (θ : ImmuneParams) :
    θ.toReducedParams.g = θ.c_inf ^ 2 := by rfl
lemma ImmuneParams.toReducedParams_h (θ : ImmuneParams) :
    θ.toReducedParams.h = θ.c_inf ^ 2 * θ.s_nr * θ.k_np := by rfl
lemma ImmuneParams.toReducedParams_i (θ : ImmuneParams) :
    θ.toReducedParams.i = θ.c_inf ^ 2 * θ.s_nr * θ.k_nn := by rfl
lemma ImmuneParams.toReducedParams_j (θ : ImmuneParams) :
    θ.toReducedParams.j = θ.c_inf ^ 2 * θ.s_nr * θ.k_nd := by rfl
lemma ImmuneParams.toReducedParams_k (θ : ImmuneParams) :
    θ.toReducedParams.k = θ.c_inf ^ 2 * θ.k_np := by rfl
lemma ImmuneParams.toReducedParams_l (θ : ImmuneParams) :
    θ.toReducedParams.l = θ.c_inf ^ 2 * θ.k_nn := by rfl
lemma ImmuneParams.toReducedParams_m (θ : ImmuneParams) :
    θ.toReducedParams.m = θ.c_inf ^ 2 * θ.k_nd := by rfl
lemma ImmuneParams.toReducedParams_n (θ : ImmuneParams) : θ.toReducedParams.n = θ.mu_nr := by rfl
lemma ImmuneParams.toReducedParams_o (θ : ImmuneParams) :
    θ.toReducedParams.o = θ.c_inf ^ 2 * θ.mu_nr := by rfl
lemma ImmuneParams.toReducedParams_p (θ : ImmuneParams) : θ.toReducedParams.p = θ.mu_n := by rfl
lemma ImmuneParams.toReducedParams_q (θ : ImmuneParams) :
    θ.toReducedParams.q = θ.c_inf ^ 12 * θ.k_dn := by rfl
lemma ImmuneParams.toReducedParams_r (θ : ImmuneParams) :
    θ.toReducedParams.r = θ.c_inf ^ 2 * θ.x_dn := by rfl
lemma ImmuneParams.toReducedParams_s (θ : ImmuneParams) : θ.toReducedParams.s = θ.x_dn := by rfl
lemma ImmuneParams.toReducedParams_t (θ : ImmuneParams) :
    θ.toReducedParams.t = θ.c_inf ^ 12 := by rfl
lemma ImmuneParams.toReducedParams_u (θ : ImmuneParams) :
    θ.toReducedParams.u = θ.c_inf ^ 2 * θ.k_cn := by rfl
lemma ImmuneParams.toReducedParams_v (θ : ImmuneParams) :
    θ.toReducedParams.v = θ.c_inf ^ 2 * θ.k_cn * θ.k_cnd := by rfl
lemma ImmuneParams.toReducedParams_w (θ : ImmuneParams) :
    θ.toReducedParams.w = θ.c_inf ^ 2 * θ.k_cnd := by rfl
lemma ImmuneParams.toReducedParams_z (θ : ImmuneParams) :
    θ.toReducedParams.z = θ.k_pn * θ.c_inf ^ 2 := by rfl
lemma ImmuneParams.toReducedParams_s_c (θ : ImmuneParams) : θ.toReducedParams.s_c = θ.s_c := by rfl
lemma ImmuneParams.toReducedParams_mu_d (θ : ImmuneParams) :
    θ.toReducedParams.mu_d = θ.mu_d := by rfl
lemma ImmuneParams.toReducedParams_mu_c (θ : ImmuneParams) :
    θ.toReducedParams.mu_c = θ.mu_c := by rfl

/-! ### Four-state immune dynamics and algebraic equivalence -/

/-- Anti-inflammatory inhibition function `F(x) = x / (1 + (C_a / c_∞)²)`. -/
def hillInhibition (c_inf C_a x : ℝ) : ℝ :=
  x / (1 + (C_a / c_inf) ^ 2)

lemma hillInhibition_def (c_inf C_a : ℝ) :
    hillInhibition c_inf C_a = fun x ↦ x / (1 + (C_a / c_inf) ^ 2) := by rfl

@[simp, grind =]
lemma hillInhibition_apply (c_inf C_a x : ℝ) :
    hillInhibition c_inf C_a x = x / (1 + (C_a / c_inf) ^ 2) := by rfl

lemma hillInhibition_zero (c_inf C_a : ℝ) : hillInhibition c_inf C_a 0 = 0 := by
  simp [hillInhibition]

lemma hillInhibition_nonneg {c_inf C_a x : ℝ} (hx : 0 ≤ x) :
    0 ≤ hillInhibition c_inf C_a x :=
  div_nonneg hx (by positivity)

/-- Combined early phagocyte activation input
`R(P, N, D) = F(k_{np} P + k_{nn} N + k_{nd} D)`. -/
def immuneR (θ : ImmuneParams) (P N D C_a : ℝ) : ℝ :=
  hillInhibition θ.c_inf C_a (θ.k_np * P + θ.k_nn * N + θ.k_nd * D)

lemma immuneR_def (θ : ImmuneParams) (P N D : ℝ) :
    immuneR θ P N D = fun C_a ↦
      hillInhibition θ.c_inf C_a (θ.k_np * P + θ.k_nn * N + θ.k_nd * D) := by rfl

@[simp, grind =]
lemma immuneR_apply (θ : ImmuneParams) (P N D C_a : ℝ) :
    immuneR θ P N D C_a =
      hillInhibition θ.c_inf C_a (θ.k_np * P + θ.k_nn * N + θ.k_nd * D) := by rfl

/-- Uncontrolled drift vector field `f(x)` on `Fin 4 → ℝ` (`x = (P, N, D, C_a)`) for the
four-state acute inflammatory response ODE system. -/
def immuneDrift (θ : ImmuneParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 =>
    θ.k_pg * x 0 * (1 - x 0 / θ.p_inf) -
      θ.k_pm * θ.s_m * x 0 / (θ.mu_m + θ.k_mp * x 0) -
      θ.k_pn * hillInhibition θ.c_inf (x 3) (x 1) * x 0
  | 1 =>
    θ.s_nr * immuneR θ (x 0) (x 1) (x 2) (x 3) /
      (θ.mu_nr + immuneR θ (x 0) (x 1) (x 2) (x 3)) - θ.mu_n * x 1
  | 2 =>
    θ.k_dn * (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6 /
      (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6) - θ.mu_d * x 2
  | 3 =>
    θ.s_c +
      θ.k_cn * hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2) /
        (1 + hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2)) - θ.mu_c * x 3

lemma immuneDrift_zero (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    immuneDrift θ x 0 =
      θ.k_pg * x 0 * (1 - x 0 / θ.p_inf) -
        θ.k_pm * θ.s_m * x 0 / (θ.mu_m + θ.k_mp * x 0) -
        θ.k_pn * hillInhibition θ.c_inf (x 3) (x 1) * x 0 := by rfl

lemma immuneDrift_one (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    immuneDrift θ x 1 =
      θ.s_nr * immuneR θ (x 0) (x 1) (x 2) (x 3) /
        (θ.mu_nr + immuneR θ (x 0) (x 1) (x 2) (x 3)) - θ.mu_n * x 1 := by rfl

lemma immuneDrift_two (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    immuneDrift θ x 2 =
      θ.k_dn * (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6 /
        (θ.x_dn ^ 6 + (hillInhibition θ.c_inf (x 3) (x 1)) ^ 6) - θ.mu_d * x 2 := by rfl

lemma immuneDrift_three (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    immuneDrift θ x 3 =
      θ.s_c +
        θ.k_cn * hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2) /
          (1 + hillInhibition θ.c_inf (x 3) (x 1 + θ.k_cnd * x 2)) - θ.mu_c * x 3 := by rfl

/-- Constant `4 × 2` control-input matrix `g(x) u = (0, u_p, 0, u_a)` for `u = (u_p, u_a)`. -/
def immuneControlMatrix (u : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => u 0
  | 2 => 0
  | 3 => u 1

@[simp, grind =] lemma immuneControlMatrix_zero (u : Fin 2 → ℝ) :
    immuneControlMatrix u 0 = 0 := by rfl
@[simp, grind =] lemma immuneControlMatrix_one (u : Fin 2 → ℝ) :
    immuneControlMatrix u 1 = u 0 := by rfl
@[simp, grind =] lemma immuneControlMatrix_two (u : Fin 2 → ℝ) :
    immuneControlMatrix u 2 = 0 := by rfl
@[simp, grind =] lemma immuneControlMatrix_three (u : Fin 2 → ℝ) :
    immuneControlMatrix u 3 = u 1 := by rfl

/-- Controlled right-hand side `f(x) + g(x) u` of the four-state immune response ODE system. -/
def immuneVectorField (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ immuneDrift θ x i + immuneControlMatrix u i

lemma immuneVectorField_def (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    immuneVectorField θ x u = fun i ↦ immuneDrift θ x i + immuneControlMatrix u i := by rfl

@[simp, grind =]
lemma immuneVectorField_apply (θ : ImmuneParams) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (i : Fin 4) :
    immuneVectorField θ x u i = immuneDrift θ x i + immuneControlMatrix u i := by rfl

/-- Algebraically rearranged drift vector field `f(x)` parameterized by `ReducedParams`. -/
def reducedImmuneDrift (ρ : ReducedParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 =>
    ρ.a * x 0 - ρ.b * x 0 ^ 2 - ρ.c * x 0 / (ρ.d + ρ.e * x 0) -
      ρ.z / (ρ.g + x 3 ^ 2) * x 0 * x 1
  | 1 =>
    (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
      (ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o) - ρ.p * x 1
  | 2 =>
    ρ.q * x 1 ^ 6 / ((ρ.r + ρ.s * x 3 ^ 2) ^ 6 + ρ.t * x 1 ^ 6) - ρ.mu_d * x 2
  | 3 =>
    ρ.s_c + (ρ.u * x 1 + ρ.v * x 2) / (ρ.g + x 3 ^ 2 + ρ.g * x 1 + ρ.w * x 2) - ρ.mu_c * x 3

lemma reducedImmuneDrift_zero (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedImmuneDrift ρ x 0 =
      ρ.a * x 0 - ρ.b * x 0 ^ 2 - ρ.c * x 0 / (ρ.d + ρ.e * x 0) -
        ρ.z / (ρ.g + x 3 ^ 2) * x 0 * x 1 := by rfl

lemma reducedImmuneDrift_one (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedImmuneDrift ρ x 1 =
      (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
        (ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o) - ρ.p * x 1 := by rfl

lemma reducedImmuneDrift_two (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedImmuneDrift ρ x 2 =
      ρ.q * x 1 ^ 6 / ((ρ.r + ρ.s * x 3 ^ 2) ^ 6 + ρ.t * x 1 ^ 6) - ρ.mu_d * x 2 := by rfl

lemma reducedImmuneDrift_three (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedImmuneDrift ρ x 3 =
      ρ.s_c + (ρ.u * x 1 + ρ.v * x 2) /
        (ρ.g + x 3 ^ 2 + ρ.g * x 1 + ρ.w * x 2) - ρ.mu_c * x 3 := by rfl

/-- Exact algebraic equivalence between the original immune response ODE right-hand side and the
rearranged rational representation on the non-negative octant (`x i ≥ 0` for all `i`). -/
theorem immuneVectorField_eq_reduced (θ : ImmuneParams) {x : Fin 4 → ℝ}
    (hx : ∀ i : Fin 4, 0 ≤ x i) (u : Fin 2 → ℝ) (i : Fin 4) :
    immuneVectorField θ x u i =
      reducedImmuneDrift θ.toReducedParams x i + immuneControlMatrix u i := by
  have hc0 : θ.c_inf ≠ 0 := θ.c_inf_pos.ne'
  have hden_ca : θ.c_inf ^ 2 + x 3 ^ 2 ≠ 0 := by positivity
  have hF : ∀ z : ℝ,
      hillInhibition θ.c_inf (x 3) z = θ.c_inf ^ 2 * z / (θ.c_inf ^ 2 + x 3 ^ 2) := by
    intro z
    dsimp only [hillInhibition]
    field_simp [hc0, hden_ca]
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hx3 : 0 ≤ x 3 := hx 3
  fin_cases i
  · dsimp only [immuneVectorField, immuneDrift, reducedImmuneDrift, ImmuneParams.toReducedParams]
    rw [hF]
    field_simp [hden_ca]
  · dsimp only [immuneVectorField, immuneDrift, reducedImmuneDrift, ImmuneParams.toReducedParams,
      immuneR]
    rw [hF]
    have hlin : 0 ≤ θ.k_np * x 0 + θ.k_nn * x 1 + θ.k_nd * x 2 := by
      have := θ.k_np_pos.le; have := θ.k_nn_pos.le; have := θ.k_nd_pos.le
      positivity
    have hden1 : θ.mu_nr + θ.c_inf ^ 2 * (θ.k_np * x 0 + θ.k_nn * x 1 + θ.k_nd * x 2) /
        (θ.c_inf ^ 2 + x 3 ^ 2) ≠ 0 := by
      have := θ.mu_nr_pos
      positivity
    have hden2 : θ.c_inf ^ 2 * θ.k_np * x 0 + θ.c_inf ^ 2 * θ.k_nn * x 1 +
        θ.c_inf ^ 2 * θ.k_nd * x 2 + θ.mu_nr * x 3 ^ 2 + θ.c_inf ^ 2 * θ.mu_nr ≠ 0 := by
      have := θ.k_np_pos.le; have := θ.k_nn_pos.le; have := θ.k_nd_pos.le
      have := θ.mu_nr_pos
      positivity
    field_simp [hden_ca, hden1, hden2]
    ring
  · dsimp only [immuneVectorField, immuneDrift, reducedImmuneDrift, ImmuneParams.toReducedParams]
    rw [hF]
    have hden1 : θ.x_dn ^ 6 + (θ.c_inf ^ 2 * x 1 / (θ.c_inf ^ 2 + x 3 ^ 2)) ^ 6 ≠ 0 := by
      have := θ.x_dn_pos; positivity
    have hden2 : (θ.c_inf ^ 2 * θ.x_dn + θ.x_dn * x 3 ^ 2) ^ 6 + θ.c_inf ^ 12 * x 1 ^ 6 ≠ 0 := by
      have := θ.x_dn_pos; positivity
    field_simp [hden_ca, hden1, hden2]
  · dsimp only [immuneVectorField, immuneDrift, reducedImmuneDrift, ImmuneParams.toReducedParams]
    rw [hF]
    have hlin : 0 ≤ x 1 + θ.k_cnd * x 2 := by
      have := θ.k_cnd_pos.le; positivity
    have hden1 : 1 + θ.c_inf ^ 2 * (x 1 + θ.k_cnd * x 2) / (θ.c_inf ^ 2 + x 3 ^ 2) ≠ 0 := by
      positivity
    have hden2 : θ.c_inf ^ 2 + x 3 ^ 2 + θ.c_inf ^ 2 * x 1 + θ.c_inf ^ 2 * θ.k_cnd * x 2 ≠ 0 := by
      have := θ.k_cnd_pos.le; positivity
    field_simp [hden_ca, hden1, hden2]
    ring

/-! ### Baseline and virtual-patient specializations and healthy equilibrium -/

/-- Reference/baseline virtual patient parameter set (`k_{pg} = 0.6`, `k_{cn} = 0.04`,
`k_{nd} = 0.02`, `k_{np} = 0.1`, `k_{cnd} = 48`, `k_{nn} = 0.01`, and `s_c / μ_c = 0.125`). -/
def baselinePatientParams : ImmuneParams where
  k_pg := 0.6
  p_inf := 20
  k_pm := 0.6
  s_m := 0.005
  mu_m := 0.002
  k_mp := 0.01
  k_pn := 1.8
  c_inf := 0.28
  s_nr := 0.08
  mu_nr := 0.12
  k_np := 0.1
  k_nn := 0.01
  k_nd := 0.02
  mu_n := 0.05
  k_dn := 0.35
  x_dn := 0.06
  mu_d := 0.02
  s_c := 0.0125
  k_cn := 0.04
  k_cnd := 48
  mu_c := 0.1
  k_pg_pos := by norm_num
  p_inf_pos := by norm_num
  k_pm_pos := by norm_num
  s_m_pos := by norm_num
  mu_m_pos := by norm_num
  k_mp_pos := by norm_num
  k_pn_pos := by norm_num
  c_inf_pos := by norm_num
  s_nr_pos := by norm_num
  mu_nr_pos := by norm_num
  k_np_pos := by norm_num
  k_nn_pos := by norm_num
  k_nd_pos := by norm_num
  mu_n_pos := by norm_num
  k_dn_pos := by norm_num
  x_dn_pos := by norm_num
  mu_d_pos := by norm_num
  s_c_pos := by norm_num
  k_cn_pos := by norm_num
  k_cnd_pos := by norm_num
  mu_c_pos := by norm_num

/-- Virtual Patient 1 parameter set (septic death outcome without treatment). -/
def patient1Params : ImmuneParams :=
  { baselinePatientParams with
    k_pg := 0.5846
    k_cn := 0.0409
    k_nd := 0.0242
    k_np := 0.1211
    k_cnd := 49.1243
    k_nn := 0.012
    k_pg_pos := by norm_num
    k_cn_pos := by norm_num
    k_nd_pos := by norm_num
    k_np_pos := by norm_num
    k_cnd_pos := by norm_num
    k_nn_pos := by norm_num }

/-- Virtual Patient 2 parameter set (aseptic death outcome without treatment). -/
def patient2Params : ImmuneParams :=
  { baselinePatientParams with
    k_pg := 0.4746
    k_cn := 0.0386
    k_nd := 0.0223
    k_np := 0.1116
    k_cnd := 46.3367
    k_nn := 0.0112
    k_pg_pos := by norm_num
    k_cn_pos := by norm_num
    k_nd_pos := by norm_num
    k_np_pos := by norm_num
    k_cnd_pos := by norm_num
    k_nn_pos := by norm_num }

lemma baselinePatientParams_fields :
    baselinePatientParams.k_pg = 0.6 ∧ baselinePatientParams.p_inf = 20 ∧
    baselinePatientParams.k_pm = 0.6 ∧ baselinePatientParams.s_m = 0.005 ∧
    baselinePatientParams.mu_m = 0.002 ∧ baselinePatientParams.k_mp = 0.01 ∧
    baselinePatientParams.k_pn = 1.8 ∧ baselinePatientParams.c_inf = 0.28 ∧
    baselinePatientParams.s_nr = 0.08 ∧ baselinePatientParams.mu_nr = 0.12 ∧
    baselinePatientParams.k_np = 0.1 ∧ baselinePatientParams.k_nn = 0.01 ∧
    baselinePatientParams.k_nd = 0.02 ∧ baselinePatientParams.mu_n = 0.05 ∧
    baselinePatientParams.k_dn = 0.35 ∧ baselinePatientParams.x_dn = 0.06 ∧
    baselinePatientParams.mu_d = 0.02 ∧ baselinePatientParams.s_c = 0.0125 ∧
    baselinePatientParams.k_cn = 0.04 ∧ baselinePatientParams.k_cnd = 48 ∧
    baselinePatientParams.mu_c = 0.1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Initial state `(P(0), N(0), D(0), C_a(0)) = (0.5360, 0.0660, 0.0477, 0.1635)` for Virtual
Patient 1. -/
def patient1InitState : Fin 4 → ℝ
  | 0 => 0.5360
  | 1 => 0.0660
  | 2 => 0.0477
  | 3 => 0.1635

lemma patient1InitState_nonneg (i : Fin 4) : 0 ≤ patient1InitState i := by
  fin_cases i <;> norm_num [patient1InitState]

/-- Initial state `(P(0), N(0), D(0), C_a(0)) = (1.0017, 0.0711, 0.0732, 0.1314)` for Virtual
Patient 2. -/
def patient2InitState : Fin 4 → ℝ
  | 0 => 1.0017
  | 1 => 0.0711
  | 2 => 0.0732
  | 3 => 0.1314

lemma patient2InitState_nonneg (i : Fin 4) : 0 ≤ patient2InitState i := by
  fin_cases i <;> norm_num [patient2InitState]

/-- Healthy pathogen-free equilibrium `(0, 0, 0, s_c / μ_c)`. -/
def healthyEquilibrium (θ : ImmuneParams) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => θ.s_c / θ.mu_c

lemma healthyEquilibrium_zero (θ : ImmuneParams) : healthyEquilibrium θ 0 = 0 := by rfl
lemma healthyEquilibrium_one (θ : ImmuneParams) : healthyEquilibrium θ 1 = 0 := by rfl
lemma healthyEquilibrium_two (θ : ImmuneParams) : healthyEquilibrium θ 2 = 0 := by rfl
lemma healthyEquilibrium_three (θ : ImmuneParams) :
    healthyEquilibrium θ 3 = θ.s_c / θ.mu_c := by rfl

lemma healthyEquilibrium_nonneg (θ : ImmuneParams) (i : Fin 4) :
    0 ≤ healthyEquilibrium θ i := by
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact div_nonneg θ.s_c_pos.le θ.mu_c_pos.le

/-- Under zero therapeutic control (`u = 0`), `healthyEquilibrium θ` is an exact equilibrium of
the four-state immune response ODE system. -/
theorem healthyEquilibrium_isEquilibrium (θ : ImmuneParams) :
    immuneVectorField θ (healthyEquilibrium θ) 0 = 0 := by
  ext i
  fin_cases i <;>
    simp [immuneVectorField, immuneDrift, immuneControlMatrix, healthyEquilibrium, immuneR,
      hillInhibition, mul_div_cancel₀ _ θ.mu_c_pos.ne']

lemma baselinePatientParams_healthy_Ca :
    healthyEquilibrium baselinePatientParams 3 = 0.125 := by
  rw [healthyEquilibrium_three, baselinePatientParams_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    baselinePatientParams_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num

/-! ### Forward invariance of the non-negative octant (Assumptions 1–2) -/

private lemma exit_time_zero {a t₁ : ℝ} (hat₁ : a ≤ t₁) {y : ℝ → ℝ}
    (hya : 0 ≤ y a) (hy_cont : ContinuousOn y (Icc a t₁)) (hy₁ : y t₁ < 0) :
    ∃ t₀ ∈ Ico a t₁, y t₀ = 0 ∧ ∀ s ∈ Ioc t₀ t₁, y s < 0 := by
  let S : Set ℝ := {s ∈ Icc a t₁ | 0 ≤ y s}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hat₁⟩, hya⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_Icc : t₀ ∈ Icc a t₁ :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hat₁⟩, hya⟩, csSup_le hS_ne fun _ hs ↦ hs.1.2⟩
  have ht₀_S : t₀ ∈ S :=
    (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_Icc.2 fun h_eq ↦ by
    rw [h_eq] at ht₀_S; linarith [ht₀_S.2]
  have hy_neg_on : ∀ s ∈ Ioc t₀ t₁, y s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩, hge⟩) hs.1
  have hy_t₀ : y t₀ = 0 := by
    refine le_antisymm ?_ ht₀_S.2
    have hlim : Tendsto y (𝓝[Ioc t₀ t₁] t₀) (𝓝 (y t₀)) :=
      (hy_cont t₀ ht₀_Icc).tendsto.mono_left
        (nhdsWithin_mono t₀ fun _ hs ↦ ⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩)
    have hne : NeBot (𝓝[Ioc t₀ t₁] t₀) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioc ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le)
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦ (hy_neg_on s hs).le)
  exact ⟨t₀, ⟨ht₀_Icc.1, ht₀_lt⟩, hy_t₀, hy_neg_on⟩

private lemma nonneg_of_deriv_add_mul_nonneg_on_Icc {a b c : ℝ} (hab : a ≤ b) {y : ℝ → ℝ}
    (hy0 : 0 ≤ y a)
    (hderiv : ∀ t ∈ Icc a b, ∃ dy : ℝ, HasDerivAt y dy t ∧ 0 ≤ dy + c * y t) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  intro t ht
  let w : ℝ → ℝ := fun s ↦ y s * Real.exp (c * s)
  have hw_deriv : ∀ s ∈ Icc a b, ∃ dw : ℝ, HasDerivAt w dw s ∧ 0 ≤ dw := by
    intro s hs
    obtain ⟨dy, hdy, hge⟩ := hderiv s hs
    refine ⟨(dy + c * y s) * Real.exp (c * s), ?_, mul_nonneg hge (Real.exp_pos _).le⟩
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    convert hdy.mul hexp using 1; ring
  let dw : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc a b then (hw_deriv s hs).choose else 0
  have hdw_spec : ∀ s ∈ Icc a b, HasDerivAt w (dw s) s ∧ 0 ≤ dw s := fun s hs ↦ by
    simp only [dw, dite_eq_left hs]; exact (hw_deriv s hs).choose_spec
  have hw_mono : MonotoneOn w (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun s hs ↦ (hdw_spec s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdw_spec s (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs ↦ (hdw_spec s (interior_subset hs)).2)
  have hle : w a ≤ w t := hw_mono (left_mem_Icc.mpr hab) ht ht.1
  dsimp only [w] at hle
  exact nonneg_of_mul_nonneg_left ((mul_nonneg hy0 (Real.exp_pos _).le).trans hle) (Real.exp_pos _)

private lemma nonneg_of_deriv_eq_mul_on_Icc {a b : ℝ} {y g : ℝ → ℝ}
    (hy0 : 0 ≤ y a)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt y (y t * g t) t)
    (hg_cont : ContinuousOn g (Icc a b)) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  by_contra hnot; push Not at hnot
  obtain ⟨t₁, ht₁, hy₁⟩ := hnot
  have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨C, hC_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨t₀, ht₀, hy_t₀, hy_neg_on⟩ :=
    exit_time_zero ht₁.1 hy0 (hy_cont.mono (Icc_subset_Icc_right ht₁.2)) hy₁
  have hy_ge_t₁ : 0 ≤ y t₁ := by
    refine nonneg_of_deriv_add_mul_nonneg_on_Icc (c := -C) ht₀.2.le (by rw [hy_t₀])
      (fun s hs ↦ ?_) t₁ (right_mem_Icc.mpr ht₀.2.le)
    have hs_ab : s ∈ Icc a b := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hy_nonpos : y s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [hy_t₀]
      · exact (hy_neg_on s ⟨hgt, hs.2⟩).le
    have hg_le : g s ≤ C :=
      le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC_bd s hs_ab)
    refine ⟨y s * g s, hderiv s hs_ab, ?_⟩
    have : 0 ≤ y s * (g s - C) := mul_nonneg_of_nonpos_of_nonpos hy_nonpos (sub_nonpos.mpr hg_le)
    linarith
  exact not_lt_of_ge hy_ge_t₁ hy₁

/-- **Forward invariance of the non-negative octant (Assumptions 1–2).**
For any positive parameter vector `θ : ImmuneParams`, any trajectory `x : ℝ → Fin 4 → ℝ` solving
the controlled ODE `x'(t) = f(x(t)) + g(x(t)) u(t)` on `[0, t_f]` (`0 ≤ t_f`) with non-negative
initial condition `x(0) ≥ 0` and non-negative controls `u(t) ≥ 0` remains in the non-negative
octant `x(t) ≥ 0` for all `t ∈ [0, t_f]`. -/
theorem positiveOctant_invariant (θ : ImmuneParams) {t_f : ℝ} (htf : 0 ≤ t_f)
    {x : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ}
    (hx_init : ∀ i : Fin 4, 0 ≤ x 0 i)
    (hu_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ j : Fin 2, 0 ≤ u t j)
    (hode : ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4,
      HasDerivAt (fun s ↦ x s i) (immuneVectorField θ (x t) (u t) i) t) :
    ∀ t ∈ Icc (0 : ℝ) t_f, ∀ i : Fin 4, 0 ≤ x t i := by
  have hx_cont : ∀ i : Fin 4, ContinuousOn (fun s ↦ x s i) (Icc (0 : ℝ) t_f) := fun i t ht ↦
    (hode t ht i).continuousAt.continuousWithinAt
  have hP_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ x t 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hP₁⟩ := hnot
    obtain ⟨t₀, ht₀, hP_t₀, hP_neg⟩ :=
      exit_time_zero ht₁.1 (hx_init 0) ((hx_cont 0).mono (Icc_subset_Icc_right ht₁.2)) hP₁
    let denomP : ℝ → ℝ := fun s ↦ θ.mu_m + θ.k_mp * x s 0
    have hdenomP_cont : ContinuousOn denomP (Icc 0 t_f) :=
      continuousOn_const.add ((hx_cont 0).const_mul θ.k_mp)
    have hdenomP_t₀ : θ.mu_m / 2 < denomP t₀ := by
      dsimp only [denomP]; rw [hP_t₀, mul_zero, add_zero]; linarith [θ.mu_m_pos]
    have hsub₀ : Icc t₀ t₁ ⊆ Icc 0 t_f :=
      fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hev : ∀ᶠ s in 𝓝[Icc t₀ t₁] t₀, θ.mu_m / 2 < denomP s :=
      ((hdenomP_cont t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩).mono hsub₀) (Ioi_mem_nhds hdenomP_t₀)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
    let t₂ : ℝ := min t₁ (t₀ + δ / 2)
    have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀.2 (by linarith)
    have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
    have hdenomP_ne : ∀ s ∈ Icc t₀ t₂, denomP s ≠ 0 := fun s hs ↦ by
      have hs_ball : s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2.trans (min_le_right t₁ (t₀ + δ / 2))]
      have hgt := hδ_ball ⟨hs_ball, ⟨hs.1, hs.2.trans ht₂_le_t₁⟩⟩
      linarith [θ.mu_m_pos]
    let gP : ℝ → ℝ := fun s ↦
      θ.k_pg * (1 - x s 0 / θ.p_inf) - θ.k_pm * θ.s_m / denomP s -
        θ.k_pn * hillInhibition θ.c_inf (x s 3) (x s 1)
    have hgP_cont : ContinuousOn gP (Icc t₀ t₂) := by
      have hsub : Icc t₀ t₂ ⊆ Icc 0 t_f :=
        fun s hs ↦ ⟨ht₀.1.trans hs.1, (hs.2.trans ht₂_le_t₁).trans ht₁.2⟩
      refine ((((continuousOn_const.sub (((hx_cont 0).mono hsub).div_const θ.p_inf)).const_mul
        θ.k_pg).sub (continuousOn_const.div (hdenomP_cont.mono hsub) hdenomP_ne)).sub ?_)
      refine (((hx_cont 1).mono hsub).div
        (continuousOn_const.add ((((hx_cont 3).mono hsub).div_const θ.c_inf).pow 2))
        (fun s _ ↦ ?_)).const_mul θ.k_pn
      change 1 + (x s 3 / θ.c_inf) ^ 2 ≠ 0; positivity
    have hP_ge_t₂ : 0 ≤ x t₂ 0 := by
      refine nonneg_of_deriv_eq_mul_on_Icc (a := t₀) (b := t₂) (y := fun s ↦ x s 0)
        (by rw [hP_t₀]) (fun s hs ↦ ?_) hgP_cont t₂ (right_mem_Icc.mpr ht₀_lt_t₂.le)
      have hs_Icc : s ∈ Icc 0 t_f :=
        ⟨ht₀.1.trans hs.1, (hs.2.trans ht₂_le_t₁).trans ht₁.2⟩
      convert hode s hs_Icc 0 using 1
      simp only [immuneVectorField, immuneDrift, immuneControlMatrix, gP, denomP]; ring
    exact not_lt_of_ge hP_ge_t₂ (hP_neg t₂ ⟨ht₀_lt_t₂, ht₂_le_t₁⟩)
  have hD_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ x t 2 := by
    refine nonneg_of_deriv_add_mul_nonneg_on_Icc (c := θ.mu_d) htf (hx_init 2) (fun s hs ↦ ?_)
    refine ⟨immuneVectorField θ (x s) (u s) 2, hode s hs 2, ?_⟩
    simp only [immuneVectorField, immuneDrift, immuneControlMatrix, add_zero, sub_add_cancel]
    have hkdn := θ.k_dn_pos.le; have hxdn := θ.x_dn_pos.le
    have h6 : 0 ≤ (hillInhibition θ.c_inf (x s 3) (x s 1)) ^ 6 :=
      Even.pow_nonneg (by decide : Even 6) _
    positivity
  have hN_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ x t 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hN₁⟩ := hnot
    obtain ⟨t₀, ht₀, hN_t₀, hN_neg⟩ :=
      exit_time_zero ht₁.1 (hx_init 1) ((hx_cont 1).mono (Icc_subset_Icc_right ht₁.2)) hN₁
    let denomN : ℝ → ℝ := fun s ↦ θ.mu_nr + immuneR θ (x s 0) (x s 1) (x s 2) (x s 3)
    have hdenomN_cont : ContinuousOn denomN (Icc 0 t_f) := by
      change ContinuousOn (fun s ↦ θ.mu_nr +
        (θ.k_np * x s 0 + θ.k_nn * x s 1 + θ.k_nd * x s 2) /
          (1 + (x s 3 / θ.c_inf) ^ 2)) (Icc 0 t_f)
      refine continuousOn_const.add (((((hx_cont 0).const_mul θ.k_np).add
        ((hx_cont 1).const_mul θ.k_nn)).add ((hx_cont 2).const_mul θ.k_nd)).div
        ((continuousOn_const (c := (1 : ℝ))).add (((hx_cont 3).div_const θ.c_inf).pow 2))
        (fun s _ ↦ ?_))
      change 1 + (x s 3 / θ.c_inf) ^ 2 ≠ 0; positivity
    have hdenomN_t₀ : θ.mu_nr / 2 < denomN t₀ := by
      have hR0 : 0 ≤ immuneR θ (x t₀ 0) (x t₀ 1) (x t₀ 2) (x t₀ 3) := by
        apply hillInhibition_nonneg
        have hp0 := hP_nonneg t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
        have hd0 := hD_nonneg t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩
        have hknp := θ.k_np_pos.le; have hknd := θ.k_nd_pos.le
        rw [hN_t₀]; nlinarith
      dsimp only [denomN]; linarith [θ.mu_nr_pos]
    have hsub₀ : Icc t₀ t₁ ⊆ Icc 0 t_f :=
      fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have hev : ∀ᶠ s in 𝓝[Icc t₀ t₁] t₀, θ.mu_nr / 2 < denomN s :=
      ((hdenomN_cont t₀ ⟨ht₀.1, ht₀.2.le.trans ht₁.2⟩).mono hsub₀) (Ioi_mem_nhds hdenomN_t₀)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
    let t₂ : ℝ := min t₁ (t₀ + δ / 2)
    have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀.2 (by linarith)
    have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
    let L_N : ℝ := 2 * θ.s_nr * θ.k_nn / θ.mu_nr + θ.mu_n
    have hN_ge_t₂ : 0 ≤ x t₂ 1 := by
      refine nonneg_of_deriv_add_mul_nonneg_on_Icc (c := -L_N) ht₀_lt_t₂.le (y := fun s ↦ x s 1)
        (by rw [hN_t₀]) (fun s hs ↦ ?_) t₂ (right_mem_Icc.mpr ht₀_lt_t₂.le)
      have hs_Icc : s ∈ Icc (0 : ℝ) t_f :=
        ⟨ht₀.1.trans hs.1, (hs.2.trans ht₂_le_t₁).trans ht₁.2⟩
      have hs_N_nonpos : x s 1 ≤ 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [hN_t₀]
        · exact (hN_neg s ⟨hgt, hs.2.trans ht₂_le_t₁⟩).le
      have hs_denom : θ.mu_nr / 2 < denomN s := by
        refine hδ_ball ⟨?_, ⟨hs.1, hs.2.trans ht₂_le_t₁⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2.trans (min_le_right t₁ (t₀ + δ / 2))]
      have hR_ge : θ.k_nn * x s 1 ≤ immuneR θ (x s 0) (x s 1) (x s 2) (x s 3) := by
        dsimp only [immuneR, hillInhibition]
        have hlin : θ.k_nn * x s 1 ≤ θ.k_np * x s 0 + θ.k_nn * x s 1 + θ.k_nd * x s 2 := by
          have := mul_nonneg θ.k_np_pos.le (hP_nonneg s hs_Icc)
          have := mul_nonneg θ.k_nd_pos.le (hD_nonneg s hs_Icc); linarith
        have hden1 : (1 : ℝ) ≤ 1 + (x s 3 / θ.c_inf) ^ 2 := by
          have : 0 ≤ (x s 3 / θ.c_inf) ^ 2 := sq_nonneg _; linarith
        have hmul : θ.k_nn * x s 1 * (1 + (x s 3 / θ.c_inf) ^ 2) ≤ θ.k_nn * x s 1 := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos θ.k_nn_pos.le hs_N_nonpos]
        rw [le_div_iff₀ (by positivity)]; linarith
      have hfrac_ge : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * x s 1 ≤
          θ.s_nr * immuneR θ (x s 0) (x s 1) (x s 2) (x s 3) / denomN s := by
        have hden_pos : 0 < denomN s := lt_trans (by have := θ.mu_nr_pos; positivity) hs_denom
        rw [le_div_iff₀ hden_pos]
        have hnum_nonpos : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * x s 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (by have := θ.s_nr_pos; have := θ.k_nn_pos; have := θ.mu_nr_pos; positivity)
            hs_N_nonpos
        have h1 : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * x s 1 * denomN s ≤
            2 * θ.s_nr * θ.k_nn / θ.mu_nr * x s 1 * (θ.mu_nr / 2) :=
          mul_le_mul_of_nonpos_left hs_denom.le hnum_nonpos
        have h2 : 2 * θ.s_nr * θ.k_nn / θ.mu_nr * x s 1 * (θ.mu_nr / 2) =
            θ.s_nr * (θ.k_nn * x s 1) := by field_simp [θ.mu_nr_pos.ne']
        have h3 : θ.s_nr * (θ.k_nn * x s 1) ≤
            θ.s_nr * immuneR θ (x s 0) (x s 1) (x s 2) (x s 3) :=
          mul_le_mul_of_nonneg_left hR_ge θ.s_nr_pos.le
        linarith
      refine ⟨immuneVectorField θ (x s) (u s) 1, hode s hs_Icc 1, ?_⟩
      simp only [immuneVectorField, immuneDrift, immuneControlMatrix, denomN] at hfrac_ge ⊢
      have hup : 0 ≤ u s 0 := hu_nonneg s hs_Icc 0
      have hmun_x : 0 ≤ -θ.mu_n * x s 1 := by nlinarith [θ.mu_n_pos]
      dsimp only [L_N]; linarith
    exact not_lt_of_ge hN_ge_t₂ (hN_neg t₂ ⟨ht₀_lt_t₂, ht₂_le_t₁⟩)
  have hCa_nonneg : ∀ t ∈ Icc (0 : ℝ) t_f, 0 ≤ x t 3 := by
    refine nonneg_of_deriv_add_mul_nonneg_on_Icc (c := θ.mu_c) htf (hx_init 3) (fun s hs ↦ ?_)
    refine ⟨immuneVectorField θ (x s) (u s) 3, hode s hs 3, ?_⟩
    simp only [immuneVectorField, immuneDrift, immuneControlMatrix]
    have hlin : 0 ≤ x s 1 + θ.k_cnd * x s 2 := by
      have := hN_nonneg s hs; have := hD_nonneg s hs; have := θ.k_cnd_pos.le; positivity
    have hF : 0 ≤ hillInhibition θ.c_inf (x s 3) (x s 1 + θ.k_cnd * x s 2) :=
      hillInhibition_nonneg hlin
    have hua : 0 ≤ u s 1 := hu_nonneg s hs 1
    have hsc := θ.s_c_pos.le; have hkcn := θ.k_cn_pos.le
    have : 0 ≤ θ.k_cn * hillInhibition θ.c_inf (x s 3) (x s 1 + θ.k_cnd * x s 2) /
        (1 + hillInhibition θ.c_inf (x s 3) (x s 1 + θ.k_cnd * x s 2)) := by positivity
    linarith
  intro t ht i
  fin_cases i
  · exact hP_nonneg t ht
  · exact hN_nonneg t ht
  · exact hD_nonneg t ht
  · exact hCa_nonneg t ht

end Papers.arxiv_1610_06655
