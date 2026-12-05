module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1605_08336.MeasurementJacobian
public import Papers.arxiv_1605_08336.TreeExactness

/-!
# Three-Bus Radial Network Factor Graph Model

This module formalizes the 3-bus radial network measurement model, factor graph topology, Jacobian
matrix, and Section V.B Footnote 2 / Section IV topological properties from Cosovic and
Vukobratovic, *Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation
Approach* (`arXiv:1605.08336v1`):

* `ThreeBusVar`, `ThreeBusNetwork`, `threeBusFlatStart`, `ThreeBusFactor`.
* Constructive `Bool`-decidable adjacency `threeBusAdj` (`threeBusAdjBool`) and factor graph
  `threeBusFactorGraph`, bridged to `LinearGaussianFactorGraph.ofNonlinearModel` and Appendix
  partial derivatives (`threeBusJacobian_eq_deriv`, `threeBusFactorGraph_eq_ofNonlinearModel`).
* Explicit 4-cycle witness `not_isAcyclic_threeBusAdj` (`Δθ₂ — f_{r_{P₁₂}} — ΔV₂ — f_{r_{P₂₃}}`).
* Decoupled 3-bus angle factor graph `threeBusAngleFactorGraph` with
  `isTree_threeBusAngleFactorGraph`.
* Section V.B Footnote 2 radial-network injection topology contrast (`isTree_endBusAngleInjection`
  vs. `not_isAcyclic_internalBusAngleInjection`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix

/-! ### 1. State Space, Network Bundle, and Constructive Adjacency -/

/-- State variable index for the 3-bus system: `.inl i` denotes voltage angle `θ_{i+1}` and
`.inr i` denotes voltage magnitude `V_{i+1}` (`x = [θ₁, θ₂, θ₃, V₁, V₂, V₃]`). -/
abbrev ThreeBusVar := Fin 3 ⊕ Fin 3

/-- Network branch parameters, measurements, and strictly positive measurement variances for the
3-bus radial network of Fig. 4. -/
@[ext]
structure ThreeBusNetwork where
  /-- Series conductance `g₁₂` of branch 1-2. -/
  g₁₂ : ℝ
  /-- Series susceptance `b₁₂` of branch 1-2. -/
  b₁₂ : ℝ
  /-- Shunt conductance `g_{s₁}` at bus 1 of branch 1-2. -/
  g_s₁ : ℝ
  /-- Series conductance `g₂₃` of branch 2-3. -/
  g₂₃ : ℝ
  /-- Series susceptance `b₂₃` of branch 2-3. -/
  b₂₃ : ℝ
  /-- Shunt conductance `g_{s₂}` at bus 2 of branch 2-3. -/
  g_s₂ : ℝ
  /-- Direct voltage magnitude measurement `z_{V₁}` at bus 1. -/
  z_V₁ : ℝ
  /-- Direct voltage angle measurement `z_{θ₂}` at bus 2. -/
  z_θ₂ : ℝ
  /-- Direct voltage angle measurement `z_{θ₃}` at bus 3. -/
  z_θ₃ : ℝ
  /-- Active power flow measurement `z_{P₁₂}` on branch 1-2. -/
  z_P₁₂ : ℝ
  /-- Active power flow measurement `z_{P₂₃}` on branch 2-3. -/
  z_P₂₃ : ℝ
  /-- Slack angle variance `v_{θ₁}` at bus 1. -/
  v_θ₁ : ℝ
  /-- Voltage magnitude measurement variance `v_{V₁}` at bus 1. -/
  v_V₁ : ℝ
  /-- Voltage angle measurement variance `v_{θ₂}` at bus 2. -/
  v_θ₂ : ℝ
  /-- Voltage angle measurement variance `v_{θ₃}` at bus 3. -/
  v_θ₃ : ℝ
  /-- Active power flow measurement variance `v_{P₁₂}` on branch 1-2. -/
  v_P₁₂ : ℝ
  /-- Active power flow measurement variance `v_P₂₃}` on branch 2-3. -/
  v_P₂₃ : ℝ
  /-- Strict positivity of `v_{θ₁}`. -/
  hv_θ₁ : 0 < v_θ₁
  /-- Strict positivity of `v_{V₁}`. -/
  hv_V₁ : 0 < v_V₁
  /-- Strict positivity of `v_{θ₂}`. -/
  hv_θ₂ : 0 < v_θ₂
  /-- Strict positivity of `v_{θ₃}`. -/
  hv_θ₃ : 0 < v_θ₃
  /-- Strict positivity of `v_{P₁₂}`. -/
  hv_P₁₂ : 0 < v_P₁₂
  /-- Strict positivity of `v_{P₂₃}`. -/
  hv_P₂₃ : 0 < v_P₂₃

/-- Flat-start state vector (`θ₁ = θ₂ = θ₃ = 0`, `V₁ = V₂ = V₃ = 1`). -/
def threeBusFlatStart : ThreeBusVar → ℝ
  | .inl _ => 0
  | .inr _ => 1

theorem threeBusFlatStart_def :
    threeBusFlatStart = fun v : ThreeBusVar ↦
      match v with
      | .inl _ => (0 : ℝ)
      | .inr _ => (1 : ℝ) := by
  ext v; cases v <;> rfl

@[simp]
theorem threeBusFlatStart_inl (i : Fin 3) : threeBusFlatStart (.inl i) = 0 := by
  unfold threeBusFlatStart; rfl

@[simp]
theorem threeBusFlatStart_inr (i : Fin 3) : threeBusFlatStart (.inr i) = 1 := by
  unfold threeBusFlatStart; rfl

/-- Factor index for the 3-bus AC factor graph (Fig. 5):
`0 = f_{r_{θ₁}}`, `1 = f_{r_{V₁}}`, `2 = f_{r_{θ₂}}`, `3 = f_{r_{θ₃}}`,
`4 = f_{r_{P₁₂}}`, `5 = f_{r_{P₂₃}}`. -/
abbrev ThreeBusFactor := Fin 6

/-- Constructive boolean incidence predicate for the 3-bus AC factor graph (Fig. 5). -/
def threeBusAdjBool (m : ThreeBusVar) (a : ThreeBusFactor) : Bool :=
  match a, m with
  | 0, .inl 0 => true
  | 1, .inr 0 => true
  | 2, .inl 1 => true
  | 3, .inl 2 => true
  | 4, .inl 0 => true
  | 4, .inl 1 => true
  | 4, .inr 0 => true
  | 4, .inr 1 => true
  | 5, .inl 1 => true
  | 5, .inl 2 => true
  | 5, .inr 1 => true
  | 5, .inr 2 => true
  | _, _ => false

/-- Bipartite incidence relation `threeBusAdj` of the 3-bus AC factor graph (Fig. 5). -/
def threeBusAdj (m : ThreeBusVar) (a : ThreeBusFactor) : Prop :=
  threeBusAdjBool m a = true

/-- Constructive decidability instance for `threeBusAdj`. -/
instance instDecidableRelThreeBusAdj : DecidableRel threeBusAdj := fun m a ↦
  inferInstanceAs (Decidable (threeBusAdjBool m a = true))

@[simp]
theorem threeBusAdj_zero_iff (m : ThreeBusVar) : threeBusAdj m 0 ↔ m = .inl 0 := by
  rcases m with i | i <;> fin_cases i <;> decide

@[simp]
theorem threeBusAdj_one_iff (m : ThreeBusVar) : threeBusAdj m 1 ↔ m = .inr 0 := by
  rcases m with i | i <;> fin_cases i <;> decide

@[simp]
theorem threeBusAdj_two_iff (m : ThreeBusVar) : threeBusAdj m 2 ↔ m = .inl 1 := by
  rcases m with i | i <;> fin_cases i <;> decide

@[simp]
theorem threeBusAdj_three_iff (m : ThreeBusVar) : threeBusAdj m 3 ↔ m = .inl 2 := by
  rcases m with i | i <;> fin_cases i <;> decide

@[simp]
theorem threeBusAdj_four_iff (m : ThreeBusVar) :
    threeBusAdj m 4 ↔ m = .inl 0 ∨ m = .inl 1 ∨ m = .inr 0 ∨ m = .inr 1 := by
  rcases m with i | i <;> fin_cases i <;> decide

@[simp]
theorem threeBusAdj_five_iff (m : ThreeBusVar) :
    threeBusAdj m 5 ↔ m = .inl 1 ∨ m = .inl 2 ∨ m = .inr 1 ∨ m = .inr 2 := by
  rcases m with i | i <;> fin_cases i <;> decide

/-! ### 2. Measurement Functions, Residuals, Jacobians, and Nonlinear Bridge -/

/-- Combined 3-bus measurement vector `h(x)` indexed by `ThreeBusFactor`, where factor `0` is the
slack bus angle `θ₁` and factors `1..5` are `V₁, θ₂, θ₃, P₁₂, P₂₃`. -/
def threeBusMeas (p : ThreeBusNetwork) (x : ThreeBusVar → ℝ) : ThreeBusFactor → ℝ
  | 0 => voltageAngleMeas 0 (x ∘ Sum.inl) (x ∘ Sum.inr)
  | 1 => voltageMagMeas 0 (x ∘ Sum.inl) (x ∘ Sum.inr)
  | 2 => voltageAngleMeas 1 (x ∘ Sum.inl) (x ∘ Sum.inr)
  | 3 => voltageAngleMeas 2 (x ∘ Sum.inl) (x ∘ Sum.inr)
  | 4 => activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 (x ∘ Sum.inl) (x ∘ Sum.inr)
  | 5 => activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 (x ∘ Sum.inl) (x ∘ Sum.inr)

/-- Measurement value vector `z` for the 3-bus system parameterized by reference slack angle
`θ₁_ref`. -/
def threeBusMeasZ (p : ThreeBusNetwork) (θ₁_ref : ℝ) : ThreeBusFactor → ℝ
  | 0 => θ₁_ref
  | 1 => p.z_V₁
  | 2 => p.z_θ₂
  | 3 => p.z_θ₃
  | 4 => p.z_P₁₂
  | 5 => p.z_P₂₃

theorem threeBusMeas_local (p : ThreeBusNetwork) (x : ThreeBusVar → ℝ)
    (a : ThreeBusFactor) (m : ThreeBusVar) (hadj : ¬ threeBusAdj m a) (t : ℝ) :
    threeBusMeas p (Function.update x m t) a = threeBusMeas p x a := by
  fin_cases a <;> rcases m with k | k <;> fin_cases k
  all_goals
    first
    | exact absurd (by decide : threeBusAdj _ _) hadj
    | simp [threeBusMeas, voltageAngleMeas_apply, voltageMagMeas_apply, activePowerFlow_apply,
        Function.comp_apply]

/-- Residual vector `r(θ, V)` of the 3-bus AC factor graph (Section IV Steps 2, 4, and 7,
`smartgrid.tex:329–379`). -/
def threeBusResiduals (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) : ThreeBusFactor → ℝ
  | 0 => 0
  | 1 => p.z_V₁ - voltageMagMeas 0 θ V
  | 2 => p.z_θ₂ - voltageAngleMeas 1 θ V
  | 3 => p.z_θ₃ - voltageAngleMeas 2 θ V
  | 4 => p.z_P₁₂ - activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 θ V
  | 5 => p.z_P₂₃ - activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 θ V

@[simp] theorem threeBusResiduals_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 0 = 0 := by unfold threeBusResiduals; rfl
@[simp] theorem threeBusResiduals_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 1 = p.z_V₁ - voltageMagMeas 0 θ V := by
  unfold threeBusResiduals; rfl
@[simp] theorem threeBusResiduals_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 2 = p.z_θ₂ - voltageAngleMeas 1 θ V := by
  unfold threeBusResiduals; rfl
@[simp] theorem threeBusResiduals_three (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 3 = p.z_θ₃ - voltageAngleMeas 2 θ V := by
  unfold threeBusResiduals; rfl
@[simp] theorem threeBusResiduals_four (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 4 = p.z_P₁₂ - activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 θ V := by
  unfold threeBusResiduals; rfl
@[simp] theorem threeBusResiduals_five (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusResiduals p θ V 5 = p.z_P₂₃ - activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 θ V := by
  unfold threeBusResiduals; rfl

/-- Variance vector of the 6 factor nodes in the 3-bus AC factor graph. -/
def threeBusVariances (p : ThreeBusNetwork) : ThreeBusFactor → ℝ
  | 0 => p.v_θ₁
  | 1 => p.v_V₁
  | 2 => p.v_θ₂
  | 3 => p.v_θ₃
  | 4 => p.v_P₁₂
  | 5 => p.v_P₂₃

@[simp] theorem threeBusVariances_zero (p : ThreeBusNetwork) :
    threeBusVariances p 0 = p.v_θ₁ := by unfold threeBusVariances; rfl
@[simp] theorem threeBusVariances_one (p : ThreeBusNetwork) :
    threeBusVariances p 1 = p.v_V₁ := by unfold threeBusVariances; rfl
@[simp] theorem threeBusVariances_two (p : ThreeBusNetwork) :
    threeBusVariances p 2 = p.v_θ₂ := by unfold threeBusVariances; rfl
@[simp] theorem threeBusVariances_three (p : ThreeBusNetwork) :
    threeBusVariances p 3 = p.v_θ₃ := by unfold threeBusVariances; rfl
@[simp] theorem threeBusVariances_four (p : ThreeBusNetwork) :
    threeBusVariances p 4 = p.v_P₁₂ := by unfold threeBusVariances; rfl
@[simp] theorem threeBusVariances_five (p : ThreeBusNetwork) :
    threeBusVariances p 5 = p.v_P₂₃ := by unfold threeBusVariances; rfl

theorem threeBusVariances_pos (p : ThreeBusNetwork) (a : ThreeBusFactor) :
    0 < threeBusVariances p a := by
  fin_cases a
  · exact p.hv_θ₁
  · exact p.hv_V₁
  · exact p.hv_θ₂
  · exact p.hv_θ₃
  · exact p.hv_P₁₂
  · exact p.hv_P₂₃

/-- Jacobian matrix `J(θ, V) : Matrix ThreeBusFactor ThreeBusVar ℝ` of the 3-bus AC measurement
model (Section IV Step 8 and Appendix, `smartgrid.tex:381–394, 696–702`). -/
def threeBusJacobian (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    Matrix ThreeBusFactor ThreeBusVar ℝ :=
  Matrix.of fun a m ↦
    match a, m with
    | 0, .inl 0 => 1
    | 1, .inr 0 => 1
    | 2, .inl 1 => 1
    | 3, .inl 2 => 1
    | 4, .inl 0 => V 0 * V 1 * (p.g₁₂ * Real.sin (θ 0 - θ 1) - p.b₁₂ * Real.cos (θ 0 - θ 1))
    | 4, .inl 1 => -(V 0 * V 1 * (p.g₁₂ * Real.sin (θ 0 - θ 1) - p.b₁₂ * Real.cos (θ 0 - θ 1)))
    | 4, .inr 0 =>
      -V 1 * (p.g₁₂ * Real.cos (θ 0 - θ 1) + p.b₁₂ * Real.sin (θ 0 - θ 1)) +
        2 * V 0 * (p.g₁₂ + p.g_s₁)
    | 4, .inr 1 => -V 0 * (p.g₁₂ * Real.cos (θ 0 - θ 1) + p.b₁₂ * Real.sin (θ 0 - θ 1))
    | 5, .inl 1 => V 1 * V 2 * (p.g₂₃ * Real.sin (θ 1 - θ 2) - p.b₂₃ * Real.cos (θ 1 - θ 2))
    | 5, .inl 2 => -(V 1 * V 2 * (p.g₂₃ * Real.sin (θ 1 - θ 2) - p.b₂₃ * Real.cos (θ 1 - θ 2)))
    | 5, .inr 1 =>
      -V 2 * (p.g₂₃ * Real.cos (θ 1 - θ 2) + p.b₂₃ * Real.sin (θ 1 - θ 2)) +
        2 * V 1 * (p.g₂₃ + p.g_s₂)
    | 5, .inr 2 => -V 1 * (p.g₂₃ * Real.cos (θ 1 - θ 2) + p.b₂₃ * Real.sin (θ 1 - θ 2))
    | _, _ => 0

@[simp] theorem threeBusJacobian_zero_inl_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 0 (.inl 0) = 1 := by unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_one_inr_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 1 (.inr 0) = 1 := by unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_two_inl_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 2 (.inl 1) = 1 := by unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_three_inl_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 3 (.inl 2) = 1 := by unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_four_inl_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 4 (.inl 0) =
      V 0 * V 1 * (p.g₁₂ * Real.sin (θ 0 - θ 1) - p.b₁₂ * Real.cos (θ 0 - θ 1)) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_four_inl_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 4 (.inl 1) =
      -(V 0 * V 1 * (p.g₁₂ * Real.sin (θ 0 - θ 1) - p.b₁₂ * Real.cos (θ 0 - θ 1))) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_four_inr_zero (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 4 (.inr 0) =
      -V 1 * (p.g₁₂ * Real.cos (θ 0 - θ 1) + p.b₁₂ * Real.sin (θ 0 - θ 1)) +
        2 * V 0 * (p.g₁₂ + p.g_s₁) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_four_inr_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 4 (.inr 1) =
      -V 0 * (p.g₁₂ * Real.cos (θ 0 - θ 1) + p.b₁₂ * Real.sin (θ 0 - θ 1)) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_five_inl_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 5 (.inl 1) =
      V 1 * V 2 * (p.g₂₃ * Real.sin (θ 1 - θ 2) - p.b₂₃ * Real.cos (θ 1 - θ 2)) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_five_inl_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 5 (.inl 2) =
      -(V 1 * V 2 * (p.g₂₃ * Real.sin (θ 1 - θ 2) - p.b₂₃ * Real.cos (θ 1 - θ 2))) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_five_inr_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 5 (.inr 1) =
      -V 2 * (p.g₂₃ * Real.cos (θ 1 - θ 2) + p.b₂₃ * Real.sin (θ 1 - θ 2)) +
        2 * V 1 * (p.g₂₃ + p.g_s₂) := by
  unfold threeBusJacobian; rfl
@[simp] theorem threeBusJacobian_five_inr_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 5 (.inr 2) =
      -V 1 * (p.g₂₃ * Real.cos (θ 1 - θ 2) + p.b₂₃ * Real.sin (θ 1 - θ 2)) := by
  unfold threeBusJacobian; rfl

/-- Exact agreement between `threeBusJacobian` and the analytical partial derivatives from
`MeasurementJacobian.lean`. -/
theorem threeBusJacobian_eq_deriv (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusJacobian p θ V 0 (.inl 0) =
      deriv (fun t ↦ voltageAngleMeas 0 (Function.update θ 0 t) V) (θ 0) ∧
    threeBusJacobian p θ V 1 (.inr 0) =
      deriv (fun t ↦ voltageMagMeas 0 θ (Function.update V 0 t)) (V 0) ∧
    threeBusJacobian p θ V 2 (.inl 1) =
      deriv (fun t ↦ voltageAngleMeas 1 (Function.update θ 1 t) V) (θ 1) ∧
    threeBusJacobian p θ V 3 (.inl 2) =
      deriv (fun t ↦ voltageAngleMeas 2 (Function.update θ 2 t) V) (θ 2) ∧
    threeBusJacobian p θ V 4 (.inl 0) =
      deriv (fun t ↦ activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 (Function.update θ 0 t) V) (θ 0) ∧
    threeBusJacobian p θ V 4 (.inl 1) =
      deriv (fun t ↦ activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 (Function.update θ 1 t) V) (θ 1) ∧
    threeBusJacobian p θ V 4 (.inr 0) =
      deriv (fun t ↦ activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 θ (Function.update V 0 t)) (V 0) ∧
    threeBusJacobian p θ V 4 (.inr 1) =
      deriv (fun t ↦ activePowerFlow p.g₁₂ p.b₁₂ p.g_s₁ 0 1 θ (Function.update V 1 t)) (V 1) ∧
    threeBusJacobian p θ V 5 (.inl 1) =
      deriv (fun t ↦ activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 (Function.update θ 1 t) V) (θ 1) ∧
    threeBusJacobian p θ V 5 (.inl 2) =
      deriv (fun t ↦ activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 (Function.update θ 2 t) V) (θ 2) ∧
    threeBusJacobian p θ V 5 (.inr 1) =
      deriv (fun t ↦ activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 θ (Function.update V 1 t)) (V 1) ∧
    threeBusJacobian p θ V 5 (.inr 2) =
      deriv (fun t ↦ activePowerFlow p.g₂₃ p.b₂₃ p.g_s₂ 1 2 θ (Function.update V 2 t)) (V 2) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  exact ⟨(deriv_voltageAngleMeas_theta_i 0 θ V).symm,
    (deriv_voltageMagMeas_V_i 0 θ V).symm,
    (deriv_voltageAngleMeas_theta_i 1 θ V).symm,
    (deriv_voltageAngleMeas_theta_i 2 θ V).symm,
    (deriv_activePowerFlow_theta_i p.g₁₂ p.b₁₂ p.g_s₁ h01 θ V).symm,
    (deriv_activePowerFlow_theta_j p.g₁₂ p.b₁₂ p.g_s₁ h01 θ V).symm,
    (deriv_activePowerFlow_V_i p.g₁₂ p.b₁₂ p.g_s₁ h01 θ V).symm,
    (deriv_activePowerFlow_V_j p.g₁₂ p.b₁₂ p.g_s₁ h01 θ V).symm,
    (deriv_activePowerFlow_theta_i p.g₂₃ p.b₂₃ p.g_s₂ h12 θ V).symm,
    (deriv_activePowerFlow_theta_j p.g₂₃ p.b₂₃ p.g_s₂ h12 θ V).symm,
    (deriv_activePowerFlow_V_i p.g₂₃ p.b₂₃ p.g_s₂ h12 θ V).symm,
    (deriv_activePowerFlow_V_j p.g₂₃ p.b₂₃ p.g_s₂ h12 θ V).symm⟩

theorem threeBusJacobian_support (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (m : ThreeBusVar) (a : ThreeBusFactor) (hadj : ¬ threeBusAdj m a) :
    threeBusJacobian p θ V a m = 0 := by
  fin_cases a <;> rcases m with i | i <;> fin_cases i <;>
    simp [threeBusAdj, threeBusAdjBool, threeBusJacobian] at hadj ⊢

/-- Full 3-bus AC linear-Gaussian factor graph at operating point `(θ, V)`. -/
def threeBusFactorGraph (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    LinearGaussianFactorGraph ThreeBusVar ThreeBusFactor where
  adj := threeBusAdj
  r := threeBusResiduals p θ V
  v := threeBusVariances p
  hv := threeBusVariances_pos p
  J := threeBusJacobian p θ V
  J_support := threeBusJacobian_support p θ V

@[simp] theorem threeBusFactorGraph_adj (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).adj = threeBusAdj := by unfold threeBusFactorGraph; rfl
@[simp] theorem threeBusFactorGraph_r (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).r = threeBusResiduals p θ V := by unfold threeBusFactorGraph; rfl
@[simp] theorem threeBusFactorGraph_v (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).v = threeBusVariances p := by unfold threeBusFactorGraph; rfl
@[simp] theorem threeBusFactorGraph_J (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).J = threeBusJacobian p θ V := by unfold threeBusFactorGraph; rfl

/-- Constructive decidability instance for `(threeBusFactorGraph p θ V).adj`. -/
instance instDecidableRelThreeBusFactorGraphAdj (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    DecidableRel (threeBusFactorGraph p θ V).adj := fun m a ↦
  decidable_of_iff (threeBusAdj m a) (by rw [threeBusFactorGraph_adj])

/-- Exact bridge equating `threeBusFactorGraph` with `LinearGaussianFactorGraph.ofNonlinearModel`
evaluated on `threeBusMeas` at `x = Sum.elim θ V` (Eqs. (1), (6), (8), and (15)). -/
theorem threeBusFactorGraph_eq_ofNonlinearModel (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    threeBusFactorGraph p θ V =
      LinearGaussianFactorGraph.ofNonlinearModel (threeBusMeas p)
        (threeBusMeasZ p (θ 0)) (threeBusVariances p) (threeBusVariances_pos p)
        threeBusAdj (fun x a m h t ↦ threeBusMeas_local p x a m h t) (Sum.elim θ V) := by
  have hcompL : (Sum.elim θ V : ThreeBusVar → ℝ) ∘ Sum.inl = θ := by ext i; rfl
  have hcompR : (Sum.elim θ V : ThreeBusVar → ℝ) ∘ Sum.inr = V := by ext i; rfl
  have hr : threeBusResiduals p θ V =
      residualVec (threeBusMeas p) (threeBusMeasZ p (θ 0)) (Sum.elim θ V) := by
    ext a
    fin_cases a <;>
      simp [threeBusResiduals, residualVec_apply, threeBusMeas, threeBusMeasZ, hcompL, hcompR]
  have hJ : threeBusJacobian p θ V = jacobianMatrix (threeBusMeas p) (Sum.elim θ V) := by
    ext a m
    by_cases hadj : threeBusAdj m a
    · obtain ⟨e0, e1, e2, e3, e40, e41, e42, e43, e51, e52, e53, e54⟩ :=
        threeBusJacobian_eq_deriv p θ V
      have hupdL : ∀ i : Fin 3, ∀ t : ℝ,
          Function.update (Sum.elim θ V) (.inl i) t ∘ Sum.inl = Function.update θ i t := by
        intro i t; ext k
        simp only [Function.comp_apply, Function.update_apply, Sum.inl.injEq, Sum.elim_inl]
      have hupdL_R : ∀ i : Fin 3, ∀ t : ℝ,
          Function.update (Sum.elim θ V) (.inl i) t ∘ Sum.inr = V := by
        intro i t; ext k
        simp only [Function.comp_apply, Function.update_apply, reduceCtorEq, ↓reduceIte,
          Sum.elim_inr]
      have hupdR : ∀ i : Fin 3, ∀ t : ℝ,
          Function.update (Sum.elim θ V) (.inr i) t ∘ Sum.inr = Function.update V i t := by
        intro i t; ext k
        simp only [Function.comp_apply, Function.update_apply, Sum.inr.injEq, Sum.elim_inr]
      have hupdR_L : ∀ i : Fin 3, ∀ t : ℝ,
          Function.update (Sum.elim θ V) (.inr i) t ∘ Sum.inl = θ := by
        intro i t; ext k
        simp only [Function.comp_apply, Function.update_apply, reduceCtorEq, ↓reduceIte,
          Sum.elim_inl]
      rw [jacobianMatrix_apply]
      fin_cases a <;> rcases m with k | k <;> fin_cases k <;>
        simp [threeBusAdj, threeBusAdjBool] at hadj
      all_goals
        simp only [threeBusMeas, Sum.elim_inl, Sum.elim_inr, hupdL, hupdL_R, hupdR, hupdR_L]
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact e40
      · exact e41
      · exact e42
      · exact e43
      · exact e51
      · exact e52
      · exact e53
      · exact e54
    · rw [threeBusJacobian_support p θ V m a hadj,
        jacobianMatrix_eq_zero_of_const (threeBusMeas p) (Sum.elim θ V) a m
          (threeBusMeas_local p (Sum.elim θ V) a m hadj)]
  exact LinearGaussianFactorGraph.ext (by simp) (by simpa using hr) (by simp) (by simpa using hJ)

/-! ### 3. Neighborhood Lemmas and Full-AC Loop Witness -/

theorem threeBusFactorGraph_varNeighbors_inr_two (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inr 2) = {5} := by
  ext a; fin_cases a <;> simp [threeBusAdj, threeBusAdjBool]

theorem threeBusFactorGraph_varNeighbors_inl_one (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).varNeighbors (.inl 1) = {2, 4, 5} := by
  ext a; fin_cases a <;> simp [threeBusAdj, threeBusAdjBool]

theorem threeBusFactorGraph_factorNeighbors_four (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 4 = {.inl 0, .inl 1, .inr 0, .inr 1} := by
  ext m; rcases m with i | i <;> fin_cases i <;> simp [threeBusAdj, threeBusAdjBool]

theorem threeBusFactorGraph_factorNeighbors_five (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).factorNeighbors 5 = {.inl 1, .inl 2, .inr 1, .inr 2} := by
  ext m; rcases m with i | i <;> fin_cases i <;> simp [threeBusAdj, threeBusAdjBool]

/-- Bipartite incidence graph of `threeBusAdj` on `ThreeBusVar ⊕ ThreeBusFactor`. -/
def threeBusBipartiteGraph : SimpleGraph (ThreeBusVar ⊕ ThreeBusFactor) where
  Adj u v := match u, v with
    | .inl m, .inr a => threeBusAdj m a
    | .inr a, .inl m => threeBusAdj m a
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

theorem threeBusFactorGraph_bipartiteGraph_eq (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusFactorGraph p θ V).bipartiteGraph = threeBusBipartiteGraph := by
  ext u v; cases u <;> cases v <;> simp [threeBusBipartiteGraph]

private def threeBusCycleWalk :
    threeBusBipartiteGraph.Walk (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 1)) :=
  SimpleGraph.Walk.cons
    (u := Sum.inl (Sum.inl 1)) (v := Sum.inr (4 : ThreeBusFactor)) (w := Sum.inl (Sum.inl 1))
    (by simp [threeBusBipartiteGraph])
    (SimpleGraph.Walk.cons
      (u := Sum.inr (4 : ThreeBusFactor)) (v := Sum.inl (Sum.inr 1)) (w := Sum.inl (Sum.inl 1))
      (by simp [threeBusBipartiteGraph])
      (SimpleGraph.Walk.cons
        (u := Sum.inl (Sum.inr 1)) (v := Sum.inr (5 : ThreeBusFactor)) (w := Sum.inl (Sum.inl 1))
        (by simp [threeBusBipartiteGraph])
        (SimpleGraph.Walk.cons
          (u := Sum.inr (5 : ThreeBusFactor)) (v := Sum.inl (Sum.inl 1))
          (w := Sum.inl (Sum.inl 1))
          (by simp [threeBusBipartiteGraph])
          SimpleGraph.Walk.nil)))

/-- Even though the physical 3-bus network of Fig. 4 is radial (a path on 3 buses), the
bipartite factor graph of `threeBusAdj` contains the 4-cycle
`Δθ₂ — f_{r_{P₁₂}} — ΔV₂ — f_{r_{P₂₃}} — Δθ₂`, so it is not acyclic (Section V.B, Footnote 2). -/
theorem not_isAcyclic_threeBusAdj : ¬ threeBusBipartiteGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  push Not
  refine ⟨Sum.inl (Sum.inl 1), threeBusCycleWalk, ?_⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  constructor
  · simp [threeBusCycleWalk, SimpleGraph.Walk.edges, SimpleGraph.Walk.darts, SimpleGraph.Dart.edge]
  · refine ⟨(fun h ↦ by cases h), ?_⟩
    dsimp [threeBusCycleWalk, SimpleGraph.Walk.support]
    simp

/-- The full 3-bus AC factor graph `threeBusFactorGraph p θ V` is loopy. -/
theorem not_isAcyclic_threeBusFactorGraph (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    ¬ (threeBusFactorGraph p θ V).bipartiteGraph.IsAcyclic := by
  rw [threeBusFactorGraph_bipartiteGraph_eq]
  exact not_isAcyclic_threeBusAdj

/-! ### 4. Decoupled Three-Bus Angle Factor Graph (Tree Case) and Footnote 2 Injection Models -/

/-- Embedding of the 5 angle-incident factors (`f_{r_{θ₁}}, f_{r_{θ₂}}, f_{r_{θ₃}}, f_{r_{P₁₂}},
f_{r_{P₂₃}}`) into `ThreeBusFactor`. -/
def threeBusAngleFactorEmbed : Fin 5 → ThreeBusFactor
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5

@[simp] theorem threeBusAngleFactorEmbed_0 : threeBusAngleFactorEmbed 0 = 0 := by
  unfold threeBusAngleFactorEmbed; rfl
@[simp] theorem threeBusAngleFactorEmbed_1 : threeBusAngleFactorEmbed 1 = 2 := by
  unfold threeBusAngleFactorEmbed; rfl
@[simp] theorem threeBusAngleFactorEmbed_2 : threeBusAngleFactorEmbed 2 = 3 := by
  unfold threeBusAngleFactorEmbed; rfl
@[simp] theorem threeBusAngleFactorEmbed_3 : threeBusAngleFactorEmbed 3 = 4 := by
  unfold threeBusAngleFactorEmbed; rfl
@[simp] theorem threeBusAngleFactorEmbed_4 : threeBusAngleFactorEmbed 4 = 5 := by
  unfold threeBusAngleFactorEmbed; rfl

/-- Constructive boolean adjacency for the decoupled 3-bus angle factor graph. -/
def threeBusAngleAdjBool (m : Fin 3) (a : Fin 5) : Bool :=
  threeBusAdjBool (.inl m) (threeBusAngleFactorEmbed a)

/-- Bipartite incidence relation for the decoupled 3-bus angle factor graph. -/
def threeBusAngleAdj (m : Fin 3) (a : Fin 5) : Prop :=
  threeBusAngleAdjBool m a = true

/-- Constructive decidability instance for `threeBusAngleAdj`. -/
instance instDecidableRelThreeBusAngleAdj : DecidableRel threeBusAngleAdj := fun m a ↦
  inferInstanceAs (Decidable (threeBusAngleAdjBool m a = true))

@[simp]
theorem threeBusAngleAdj_iff (m : Fin 3) (a : Fin 5) :
    threeBusAngleAdj m a ↔ threeBusAdj (.inl m) (threeBusAngleFactorEmbed a) :=
  Iff.rfl

/-- Decoupled 3-bus angle linear-Gaussian factor graph over variables `Δθ₁, Δθ₂, Δθ₃` (`Fin 3`)
and factors `f_{r_{θ₁}}, f_{r_{θ₂}}, f_{r_{θ₃}}, f_{r_{P₁₂}}, f_{r_{P₂₃}}` (`Fin 5`). -/
def threeBusAngleFactorGraph (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    LinearGaussianFactorGraph (Fin 3) (Fin 5) where
  adj := threeBusAngleAdj
  r a := threeBusResiduals p θ V (threeBusAngleFactorEmbed a)
  v a := threeBusVariances p (threeBusAngleFactorEmbed a)
  hv a := threeBusVariances_pos p (threeBusAngleFactorEmbed a)
  J := Matrix.of fun a m ↦ threeBusJacobian p θ V (threeBusAngleFactorEmbed a) (.inl m)
  J_support m a hadj :=
    threeBusJacobian_support p θ V (.inl m) (threeBusAngleFactorEmbed a) hadj

@[simp]
theorem threeBusAngleFactorGraph_adj (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusAngleFactorGraph p θ V).adj = threeBusAngleAdj := by
  unfold threeBusAngleFactorGraph; rfl

@[simp]
theorem threeBusAngleFactorGraph_J (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (a : Fin 5) (m : Fin 3) :
    (threeBusAngleFactorGraph p θ V).J a m =
      threeBusJacobian p θ V (threeBusAngleFactorEmbed a) (.inl m) := by
  unfold threeBusAngleFactorGraph; rfl

/-- Constructive decidability instance for `(threeBusAngleFactorGraph p θ V).adj`. -/
instance instDecidableRelThreeBusAngleFactorGraphAdj
    (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    DecidableRel (threeBusAngleFactorGraph p θ V).adj := fun m a ↦
  decidable_of_iff (threeBusAngleAdj m a) (by rw [threeBusAngleFactorGraph_adj])

private lemma threeBusAngle_bipartiteGraph_connected (p : ThreeBusNetwork)
    (θ V : Fin 3 → ℝ) :
    (threeBusAngleFactorGraph p θ V).bipartiteGraph.Connected := by
  let G := (threeBusAngleFactorGraph p θ V).bipartiteGraph
  have hreach0 : ∀ u : Fin 3 ⊕ Fin 5, G.Reachable (.inl 0) u := by
    have h0_inr0 : G.Adj (.inl 0) (.inr 0) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have h0_inr3 : G.Adj (.inl 0) (.inr 3) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have hinr3_1 : G.Adj (.inr 3) (.inl 1) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have h1_inr1 : G.Adj (.inl 1) (.inr 1) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have h1_inr4 : G.Adj (.inl 1) (.inr 4) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have hinr4_2 : G.Adj (.inr 4) (.inl 2) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have h2_inr2 : G.Adj (.inl 2) (.inr 2) := by
      simp [G, threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]
    have h01 : G.Reachable (.inl 0) (.inl 1) := h0_inr3.reachable.trans hinr3_1.reachable
    have h02 : G.Reachable (.inl 0) (.inl 2) :=
      h01.trans (h1_inr4.reachable.trans hinr4_2.reachable)
    intro u
    rcases u with i | a
    · fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact h01
      · exact h02
    · fin_cases a
      · exact h0_inr0.reachable
      · exact h01.trans h1_inr1.reachable
      · exact h02.trans h2_inr2.reachable
      · exact h0_inr3.reachable
      · exact h01.trans h1_inr4.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private def threeBusAngleEdgeEquiv (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusAngleFactorGraph p θ V).bipartiteGraph.edgeSet ≃ Fin 7 where
  toFun e :=
    if e.1 = s(.inl 0, .inr 0) then 0
    else if e.1 = s(.inl 1, .inr 1) then 1
    else if e.1 = s(.inl 2, .inr 2) then 2
    else if e.1 = s(.inl 0, .inr 3) then 3
    else if e.1 = s(.inl 1, .inr 3) then 4
    else if e.1 = s(.inl 1, .inr 4) then 5
    else 6
  invFun
    | 0 => ⟨s(.inl 0, .inr 0), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 1 => ⟨s(.inl 1, .inr 1), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 2 => ⟨s(.inl 2, .inr 2), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 3 => ⟨s(.inl 0, .inr 3), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 4 => ⟨s(.inl 1, .inr 3), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 5 => ⟨s(.inl 1, .inr 4), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
    | 6 => ⟨s(.inl 2, .inr 4), by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  left_inv e := by
    obtain ⟨x, hx⟩ := e
    induction x using Sym2.ind with
    | _ u v =>
      have hadj : (threeBusAngleFactorGraph p θ V).bipartiteGraph.Adj u v := hx
      rcases u with i | a <;> rcases v with j | b
      · simp at hadj
      · fin_cases i <;> fin_cases b <;>
          simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool] at hadj <;> ext <;> simp
      · fin_cases a <;> fin_cases j <;>
          simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool] at hadj <;>
          exact Subtype.ext (by simp [Sym2.eq_swap])
      · simp at hadj
  right_inv k := by
    fin_cases k <;> simp

/-- **Tree Topology of the Decoupled 3-Bus Angle Factor Graph**: the bipartite incidence graph of
`threeBusAngleFactorGraph p θ V` is a tree (`IsTree`). -/
theorem isTree_threeBusAngleFactorGraph (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    (threeBusAngleFactorGraph p θ V).bipartiteGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨threeBusAngle_bipartiteGraph_connected p θ V, ?_⟩
  have hcardE : Nat.card (threeBusAngleFactorGraph p θ V).bipartiteGraph.edgeSet = 7 := by
    rw [Nat.card_congr (threeBusAngleEdgeEquiv p θ V), Nat.card_fin]
  have hcardV : Nat.card (Fin 3 ⊕ Fin 5) = 8 := by simp
  rw [hcardE, hcardV]

theorem threeBusAngle_deg2 (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ)
    (m : Fin 3) (a : Fin 5) (hadj : (threeBusAngleFactorGraph p θ V).adj m a) :
    (((threeBusAngleFactorGraph p θ V).varNeighbors m).erase a).Nonempty := by
  have hmem : a ∈ (threeBusAngleFactorGraph p θ V).varNeighbors m :=
    (LinearGaussianFactorGraph.mem_varNeighbors _).mpr hadj
  fin_cases m <;> fin_cases a <;>
    simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool] at hmem
  · exact ⟨3, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨0, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨3, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨1, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨1, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨4, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩
  · exact ⟨2, by simp [threeBusAngleAdj, threeBusAngleAdjBool, threeBusAdjBool]⟩

/-- Bipartite incidence graph for the 3-bus radial decoupled angle model with direct angle
measurements `0, 1, 2` and power injection measurements only at end buses `1` (`3`, incident to
`{0, 1}`) and `3` (`4`, incident to `{1, 2}`) (Section V.B, Footnote 2). -/
def endBusInjectionBipartiteGraph : SimpleGraph (Fin 3 ⊕ Fin 5) where
  Adj u v := match u, v with
    | .inl m, .inr a => threeBusAngleAdj m a
    | .inr a, .inl m => threeBusAngleAdj m a
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- **Section V.B, Footnote 2 (Acyclic End-Bus Injection Case)**: on a 3-bus radial path `1 — 2 — 3`
in the decoupled angle model where only the end buses carry power injection measurements (`P₁`
incident to `{θ₁, θ₂}`, `P₃` incident to `{θ₂, θ₃}`), the resulting factor graph is a tree. -/
theorem isTree_endBusAngleInjection (p : ThreeBusNetwork) (θ V : Fin 3 → ℝ) :
    endBusInjectionBipartiteGraph.IsTree := by
  have heq : endBusInjectionBipartiteGraph = (threeBusAngleFactorGraph p θ V).bipartiteGraph := by
    ext u v; cases u <;> cases v <;> simp [endBusInjectionBipartiteGraph]
  rw [heq]
  exact isTree_threeBusAngleFactorGraph p θ V

/-- Constructive boolean adjacency when an internal-bus injection `P₂` (`5`, incident to
`{0, 1, 2}`) is added alongside end-bus injection `P₁` (`3`, incident to `{0, 1}`) and `P₃` (`4`)
on the 3-bus radial network (Section V.B, Footnote 2). -/
def internalBusInjectionAdjBool (m : Fin 3) (a : Fin 6) : Bool :=
  match a with
  | ⟨k, _⟩ => if h5 : k < 5 then threeBusAngleAdjBool m ⟨k, h5⟩ else true

/-- Bipartite graph of the 3-bus radial decoupled model including internal-bus injection `P₂`. -/
def internalBusInjectionBipartiteGraph : SimpleGraph (Fin 3 ⊕ Fin 6) where
  Adj u v := match u, v with
    | .inl m, .inr a => internalBusInjectionAdjBool m a = true
    | .inr a, .inl m => internalBusInjectionAdjBool m a = true
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

private def internalBusCycleWalk :
    internalBusInjectionBipartiteGraph.Walk (Sum.inl 0) (Sum.inl 0) :=
  SimpleGraph.Walk.cons
    (u := Sum.inl (0 : Fin 3)) (v := Sum.inr (3 : Fin 6)) (w := Sum.inl (0 : Fin 3))
    (by unfold internalBusInjectionBipartiteGraph; rfl)
    (SimpleGraph.Walk.cons
      (u := Sum.inr (3 : Fin 6)) (v := Sum.inl (1 : Fin 3)) (w := Sum.inl (0 : Fin 3))
      (by unfold internalBusInjectionBipartiteGraph; rfl)
      (SimpleGraph.Walk.cons
        (u := Sum.inl (1 : Fin 3)) (v := Sum.inr (5 : Fin 6)) (w := Sum.inl (0 : Fin 3))
        (by unfold internalBusInjectionBipartiteGraph; rfl)
        (SimpleGraph.Walk.cons
          (u := Sum.inr (5 : Fin 6)) (v := Sum.inl (0 : Fin 3)) (w := Sum.inl (0 : Fin 3))
          (by unfold internalBusInjectionBipartiteGraph; rfl)
          SimpleGraph.Walk.nil)))

/-- **Section V.B, Footnote 2 (Loopy Internal-Bus Injection Case)**: adding an internal-bus power
injection measurement `P₂` on the middle bus of the 3-bus radial network creates the 4-cycle
`θ₁ — f_{P₁} — θ₂ — f_{P₂} — θ₁`, destroying acyclicity. -/
theorem not_isAcyclic_internalBusAngleInjection :
    ¬ internalBusInjectionBipartiteGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  push Not
  refine ⟨Sum.inl 0, internalBusCycleWalk, ?_⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  constructor
  · simp [internalBusCycleWalk, SimpleGraph.Walk.edges, SimpleGraph.Walk.darts,
      SimpleGraph.Dart.edge]
  · refine ⟨(fun h ↦ by cases h), ?_⟩
    dsimp [internalBusCycleWalk, SimpleGraph.Walk.support]
    simp

end Papers.arxiv_1605_08336
