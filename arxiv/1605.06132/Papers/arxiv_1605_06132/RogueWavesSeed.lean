module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge P. Mukam, Victor K. Kuetche, Thomas
   B. Bouetou, "Generalized Darboux transformation and higher-order rogue wave solutions to the
   Manakov system", arXiv:1605.06132 (v1), https://arxiv.org/abs/1605.06132. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1605_06132.GeneralizedDarbouxJet

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Plane-Wave Seed, Polarization Reduction, and Analytic Lax Jet for Rogue Waves

Formalizes the continuous-wave seed `(u[0], v[0]) = (a e^{iβt}, b e^{iβt})` with `β = a² + b²`
(Equation (29)), establishes the exact polarization and scaling reduction from scalar unit-amplitude
wave solutions to vector Manakov solutions under `iteratedGeneralizedDarboux`, and constructs the
analytic `3`-jet at `λ₁ = (2/3)i` generating first-, second-, and third-order rogue waves
(Equations (30)–(31) and Appendix).

## Main declarations

- `Papers.arxiv_1605_06132.planeWaveU`
- `Papers.arxiv_1605_06132.planeWaveV`
- `Papers.arxiv_1605_06132.isManakovSolution_planeWave`
- `Papers.arxiv_1605_06132.polarizeFieldU`
- `Papers.arxiv_1605_06132.polarizeFieldV`
- `Papers.arxiv_1605_06132.isManakovSolution_polarizeField`
- `Papers.arxiv_1605_06132.scalarRogueJet`
- `Papers.arxiv_1605_06132.isManakovLaxJetAt_scalarRogueJet`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 3 (Equations (29)–(31)) and Section 6 (Appendix).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

/-! ### Plane-Wave Seed (Equation (29)) -/

/-- First component `u[0](x, t) = a exp(i (a² + b²) t)` of the plane-wave seed (Equation (29)). -/
@[expose] noncomputable def planeWaveU (a b : ℝ) (_x t : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ))

/-- Second component `v[0](x, t) = b exp(i (a² + b²) t)` of the plane-wave seed (Equation (29)). -/
@[expose] noncomputable def planeWaveV (a b : ℝ) (_x t : ℝ) : ℂ :=
  (b : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ))

/-- Unit-amplitude scalar plane wave `U₀(X, T) = exp(i T)`. -/
@[expose] noncomputable def unitPlaneWaveU (_X T : ℝ) : ℂ :=
  Complex.exp (I * (T : ℂ))

private lemma hasDerivAt_exp_it (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (c : ℂ) * (s : ℂ)))
      (I * (c : ℂ) * Complex.exp (I * (c : ℂ) * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ I * (c : ℂ) * (s : ℂ)) (I * (c : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (c : ℂ))
  have hcomp := (Complex.hasDerivAt_exp (I * (c : ℂ) * (t : ℂ))).comp t hlin
  refine hcomp.congr_deriv ?_
  ring

/-- The plane-wave seed `(u[0], v[0])` is an exact global solution to the focusing Manakov system
for all real amplitudes `a, b : ℝ` (Equation (29)). -/
theorem isManakovSolution_planeWave (a b : ℝ) :
    IsManakovSolution (planeWaveU a b) (planeWaveV a b) := by
  rw [isManakovSolution_iff]
  intro x t
  let beta : ℝ := a ^ 2 + b ^ 2
  have hux (y : ℝ) : HasDerivAt (fun z ↦ planeWaveU a b z t) 0 y := by
    simpa [planeWaveU] using hasDerivAt_const y (planeWaveU a b x t)
  have hvx (y : ℝ) : HasDerivAt (fun z ↦ planeWaveV a b z t) 0 y := by
    simpa [planeWaveV] using hasDerivAt_const y (planeWaveV a b x t)
  have hpx : partialX (planeWaveU a b) = fun _ _ ↦ 0 := by
    funext y s; rw [partialX_def]; exact (hasDerivAt_const y (planeWaveU a b y s)).deriv
  have hpxv : partialX (planeWaveV a b) = fun _ _ ↦ 0 := by
    funext y s; rw [partialX_def]; exact (hasDerivAt_const y (planeWaveV a b y s)).deriv
  have huxx : HasDerivAt (fun y ↦ partialX (planeWaveU a b) y t) 0 x := by
    rw [hpx]; exact hasDerivAt_const x 0
  have hvxx : HasDerivAt (fun y ↦ partialX (planeWaveV a b) y t) 0 x := by
    rw [hpxv]; exact hasDerivAt_const x 0
  have hut :
      HasDerivAt (fun s ↦ planeWaveU a b x s) (I * (beta : ℂ) * planeWaveU a b x t) t := by
    have hd := (hasDerivAt_exp_it beta t).const_mul (a : ℂ)
    refine hd.congr_deriv ?_
    simp [planeWaveU, beta]
    ring
  have hvt :
      HasDerivAt (fun s ↦ planeWaveV a b x s) (I * (beta : ℂ) * planeWaveV a b x t) t := by
    have hd := (hasDerivAt_exp_it beta t).const_mul (b : ℂ)
    refine hd.congr_deriv ?_
    simp [planeWaveV, beta]
    ring
  have hnorm : ‖planeWaveU a b x t‖ ^ 2 + ‖planeWaveV a b x t‖ ^ 2 = beta := by
    have hexp : ‖Complex.exp (I * (beta : ℂ) * (t : ℂ))‖ = 1 := by
      have heq : I * (beta : ℂ) * (t : ℂ) = ((beta * t : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    simp only [planeWaveU, planeWaveV, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp,
      mul_one, sq_abs, beta]
  rw [isManakovSolutionAt_iff, isManakovRegularAt_iff, manakovResidualU_def, manakovResidualV_def,
    partialT_def, partialT_def, partialXX_def, partialXX_def]
  refine ⟨⟨(hux x).differentiableAt, (hvx x).differentiableAt, huxx.differentiableAt,
    hvxx.differentiableAt, hut.differentiableAt, hvt.differentiableAt⟩, ?_, ?_⟩
  · rw [hut.deriv, huxx.deriv, hnorm]
    simp only [planeWaveU, beta]
    push_cast
    ring_nf
    simp [I_sq]
  · rw [hvt.deriv, hvxx.deriv, hnorm]
    simp only [planeWaveV, beta]
    push_cast
    ring_nf
    simp [I_sq]

/-! ### Polarization and Scaling Reduction from Scalar NLS to Manakov -/

/-- First component `a U(√(a² + b²) x, (a² + b²) t)` of a polarized scalar wave `U`. -/
@[expose] noncomputable def polarizeFieldU (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (a : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)

/-- Second component `b U(√(a² + b²) x, (a² + b²) t)` of a polarized scalar wave `U`. -/
@[expose] noncomputable def polarizeFieldV (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (b : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)

/-- Polarization embedding `(φ₁, φ₂) ↦ [φ₁, (a/√β) φ₂, (b/√β) φ₂]ᵀ` into `ℂ³`. -/
@[expose] noncomputable def polarizeVec (a b : ℝ) (φ : ℂ × ℂ) : Fin 3 → ℂ :=
  let s : ℂ := (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
  ![φ.1, ((a : ℂ) / s) * φ.2, ((b : ℂ) / s) * φ.2]

/-- Polarized jet `m ↦ polarizeVec a b ((s⁻¹)^m • φ_jet m (s x) (β t))`. -/
@[expose] noncomputable def polarizeJet (a b : ℝ) (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ)
    (m : ℕ) (x t : ℝ) : Fin 3 → ℂ :=
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let beta : ℝ := a ^ 2 + b ^ 2
  polarizeVec a b (((s : ℂ)⁻¹ ^ m) • φ_jet m (s * x) (beta * t))

/-- Polarization of `unitPlaneWaveU` recovers `(planeWaveU a b, planeWaveV a b)`. -/
theorem polarizeField_unitPlaneWave (a b : ℝ) :
    polarizeFieldU a b unitPlaneWaveU = planeWaveU a b ∧
    polarizeFieldV a b unitPlaneWaveU = planeWaveV a b := by
  constructor <;> funext x t <;> simp [polarizeFieldU, polarizeFieldV, unitPlaneWaveU, planeWaveU,
    planeWaveV, mul_assoc]

/-- Any scalar focusing NLS solution `U` (`IsManakovSolution U 0`) lifts via polarization and
scaling to a vector solution `(polarizeFieldU a b U, polarizeFieldV a b U)` of the Manakov
system. -/
theorem isManakovSolution_polarizeField {a b : ℝ} {U : ℝ → ℝ → ℂ}
    (hU : IsManakovSolution U 0) :
    IsManakovSolution (polarizeFieldU a b U) (polarizeFieldV a b U) := by
  rw [isManakovSolution_iff] at hU ⊢
  intro x t
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let beta : ℝ := a ^ 2 + b ^ 2
  have hs_sq : s ^ 2 = beta := Real.sq_sqrt (by positivity)
  have hsol := isManakovSolutionAt_iff.mp (hU (s * x) (beta * t))
  have hreg := isManakovRegularAt_iff.mp hsol.1
  rcases hreg with ⟨hreg1, _, hreg3, _, hreg5, _⟩
  have hUx : HasDerivAt (fun z ↦ U (s * z) (beta * t))
      ((s : ℂ) * partialX U (s * x) (beta * t)) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    have hcomp := hreg1.hasDerivAt.scomp x hlin
    simpa [Function.comp_def, partialX_def, real_smul] using hcomp
  have hUt : HasDerivAt (fun r ↦ U (s * x) (beta * r))
      ((beta : ℂ) * partialT U (s * x) (beta * t)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ beta * r) beta t := by
      simpa using (hasDerivAt_id t).const_mul beta
    have hcomp := hreg5.hasDerivAt.scomp t hlin
    simpa [Function.comp_def, partialT_def, real_smul] using hcomp
  have hpx_eq : partialX (polarizeFieldU a b U) =
      fun y r ↦ (a : ℂ) * ((s : ℂ) * partialX U (s * y) (beta * r)) := by
    funext y r
    have hsol' := isManakovSolutionAt_iff.mp (hU (s * y) (beta * r))
    have hreg' := isManakovRegularAt_iff.mp hsol'.1
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s y := by
      simpa using (hasDerivAt_id y).const_mul s
    have hcomp := (hreg'.1.hasDerivAt.scomp y hlin).const_mul (a : ℂ)
    rw [partialX_def]
    change deriv (fun y ↦ (a : ℂ) * ((fun y ↦ U y (beta * r)) ∘ HMul.hMul s) y) y = _
    rw [hcomp.deriv]
    simp [partialX_def, real_smul]
  have hpxv_eq : partialX (polarizeFieldV a b U) =
      fun y r ↦ (b : ℂ) * ((s : ℂ) * partialX U (s * y) (beta * r)) := by
    funext y r
    have hsol' := isManakovSolutionAt_iff.mp (hU (s * y) (beta * r))
    have hreg' := isManakovRegularAt_iff.mp hsol'.1
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s y := by
      simpa using (hasDerivAt_id y).const_mul s
    have hcomp := (hreg'.1.hasDerivAt.scomp y hlin).const_mul (b : ℂ)
    rw [partialX_def]
    change deriv (fun y ↦ (b : ℂ) * ((fun y ↦ U y (beta * r)) ∘ HMul.hMul s) y) y = _
    rw [hcomp.deriv]
    simp [partialX_def, real_smul]
  have hUxx : HasDerivAt (fun y ↦ partialX (polarizeFieldU a b U) y t)
      ((a : ℂ) * ((beta : ℂ) * partialXX U (s * x) (beta * t))) x := by
    rw [hpx_eq]
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    have hcomp := ((hreg3.hasDerivAt.scomp x hlin).const_mul (s : ℂ)).const_mul (a : ℂ)
    refine hcomp.congr_deriv ?_
    have hs_c : (s : ℂ) * (s : ℂ) = (beta : ℂ) := by exact_mod_cast (sq s ▸ hs_sq)
    simp only [partialXX_def, real_smul]
    linear_combination (a : ℂ) * deriv (fun y ↦ partialX U y (beta * t)) (s * x) * hs_c
  have hVxx : HasDerivAt (fun y ↦ partialX (polarizeFieldV a b U) y t)
      ((b : ℂ) * ((beta : ℂ) * partialXX U (s * x) (beta * t))) x := by
    rw [hpxv_eq]
    have hlin : HasDerivAt (fun z : ℝ ↦ s * z) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    have hcomp := ((hreg3.hasDerivAt.scomp x hlin).const_mul (s : ℂ)).const_mul (b : ℂ)
    refine hcomp.congr_deriv ?_
    have hs_c : (s : ℂ) * (s : ℂ) = (beta : ℂ) := by exact_mod_cast (sq s ▸ hs_sq)
    simp only [partialXX_def, real_smul]
    linear_combination (b : ℂ) * deriv (fun y ↦ partialX U y (beta * t)) (s * x) * hs_c
  have hresU := hsol.2.1
  rw [manakovResidualU_def] at hresU
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hresU
  have hnorm_pol :
      ‖polarizeFieldU a b U x t‖ ^ 2 + ‖polarizeFieldV a b U x t‖ ^ 2 =
        beta * ‖U (s * x) (beta * t)‖ ^ 2 := by
    simp only [polarizeFieldU, polarizeFieldV, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, beta]
    ring
  rw [isManakovSolutionAt_iff, isManakovRegularAt_iff, manakovResidualU_def, manakovResidualV_def,
    partialT_def, partialT_def, partialXX_def, partialXX_def]
  refine ⟨⟨(hUx.const_mul (a : ℂ)).differentiableAt,
    (hUx.const_mul (b : ℂ)).differentiableAt, hUxx.differentiableAt, hVxx.differentiableAt,
    (hUt.const_mul (a : ℂ)).differentiableAt, (hUt.const_mul (b : ℂ)).differentiableAt⟩, ?_, ?_⟩
  · have hfnU : (fun r ↦ polarizeFieldU a b U x r) = fun r ↦ (a : ℂ) * U (s * x) (beta * r) := rfl
    rw [hfnU, (hUt.const_mul (a : ℂ)).deriv, hUxx.deriv, hnorm_pol]
    have hmul := congrArg (fun z : ℂ ↦ (a : ℂ) * ((beta : ℂ) * z)) hresU
    simp only [mul_zero] at hmul
    push_cast at hmul ⊢
    simp only [polarizeFieldU, s, beta] at hmul ⊢
    linear_combination hmul
  · have hfnV : (fun r ↦ polarizeFieldV a b U x r) = fun r ↦ (b : ℂ) * U (s * x) (beta * r) := rfl
    rw [hfnV, (hUt.const_mul (b : ℂ)).deriv, hVxx.deriv, hnorm_pol]
    have hmul := congrArg (fun z : ℂ ↦ (b : ℂ) * ((beta : ℂ) * z)) hresU
    simp only [mul_zero] at hmul
    push_cast at hmul ⊢
    simp only [polarizeFieldV, s, beta] at hmul ⊢
    linear_combination hmul

/-! ### Scalar Unit-Amplitude Darboux Hierarchy and Exact Polarization Commutation -/

/-- One-step scalar Darboux field update `U[1] = U + 3i (λ₁ - λ₁*) φ₁ φ₂* / (|φ₁|² + |φ₂|²)`. -/
@[expose] noncomputable def scalarDarbouxField (U : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (φ : ℝ → ℝ → ℂ × ℂ) (X T : ℝ) : ℂ :=
  let v := φ X T
  let denom : ℂ := ((‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ)
  U X T + 3 * I * (lam1 - star lam1) * v.1 * star v.2 / denom

/-- One-step scalar base Darboux operator `T₁^{sc}(φ, λ₁) ψ` on `ℂ × ℂ`. -/
@[expose] noncomputable def scalarDarbouxAtBase (φ : ℂ × ℂ) (lam1 : ℂ) (ψ : ℂ × ℂ) : ℂ × ℂ :=
  let denom : ℂ := ((‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 : ℝ) : ℂ)
  let c : ℂ := (lam1 - star lam1) / denom
  (c * (‖φ.2‖ ^ 2 : ℂ) * ψ.1 - c * φ.1 * star φ.2 * ψ.2,
    -c * φ.2 * star φ.1 * ψ.1 + c * (‖φ.1‖ ^ 2 : ℂ) * ψ.2)

/-- Scalar shifted Darboux jet step `m ↦ φ_jet m + T₁^{sc}(φ_jet 0, λ₁) (φ_jet (m + 1))`. -/
@[expose] noncomputable def scalarDarbouxStepJet (lam1 : ℂ) (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ)
    (m : ℕ) (X T : ℝ) : ℂ × ℂ :=
  φ_jet m X T + scalarDarbouxAtBase (φ_jet 0 X T) lam1 (φ_jet (m + 1) X T)

/-- Recursive `N`-step scalar generalized Darboux state `(U[N], φ_jet_N)` on `unitPlaneWaveU`. -/
@[expose] noncomputable def scalarIteratedDarboux (U0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ) :
    ℕ → (ℝ → ℝ → ℂ) × (ℕ → ℝ → ℝ → ℂ × ℂ)
  | 0 => (U0, φ_jet)
  | k + 1 =>
    let prev := scalarIteratedDarboux U0 lam1 φ_jet k
    (scalarDarbouxField prev.1 lam1 (prev.2 0), scalarDarbouxStepJet lam1 prev.2)

private lemma polarizeVec_zero (a b : ℝ) (φ : ℂ × ℂ) : polarizeVec a b φ 0 = φ.1 := rfl

private lemma polarizeVec_one (a b : ℝ) (φ : ℂ × ℂ) :
    polarizeVec a b φ 1 = ((a : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)) * φ.2 := rfl

private lemma polarizeVec_two (a b : ℝ) (φ : ℂ × ℂ) :
    polarizeVec a b φ 2 = ((b : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)) * φ.2 := rfl

private lemma vecNormSq_polarizeVec {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) (φ : ℂ × ℂ) :
    vecNormSq (polarizeVec a b φ) = ‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 := by
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h] at hs_sq
    exact hbeta (by linarith)
  rw [vecNormSq_def, polarizeVec_zero, polarizeVec_one, polarizeVec_two]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  change ‖φ.1‖ ^ 2 + (|a| / s * ‖φ.2‖) ^ 2 + (|b| / s * ‖φ.2‖) ^ 2 = ‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2
  field_simp [hs_ne]
  have h1 : |a| ^ 2 + |b| ^ 2 = s ^ 2 := by rw [sq_abs, sq_abs, hs_sq]
  linear_combination ‖φ.2‖ ^ 2 * h1

private lemma darbouxField_polarize {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (U : ℝ → ℝ → ℂ) (lam1 : ℂ) (φ : ℝ → ℝ → ℂ × ℂ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let beta : ℝ := a ^ 2 + b ^ 2
    darbouxFieldU (polarizeFieldU a b U) ((s : ℂ) * lam1)
      (fun x t ↦ polarizeVec a b (φ (s * x) (beta * t))) =
      polarizeFieldU a b (scalarDarbouxField U lam1 φ) ∧
    darbouxFieldV (polarizeFieldV a b U) ((s : ℂ) * lam1)
      (fun x t ↦ polarizeVec a b (φ (s * x) (beta * t))) =
      polarizeFieldV a b (scalarDarbouxField U lam1 φ) := by
  intro s beta
  have hs_sq : s ^ 2 = beta := Real.sq_sqrt (by positivity)
  have hs_ne : (s : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr fun h ↦ hbeta ?_
    have : s ^ 2 = 0 := by rw [h]; ring
    linarith [hs_sq]
  have hs_def : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = (s : ℂ) := rfl
  have hstar_s : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  have hstar_a : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hstar_b : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
  constructor
  · funext x t
    have hnorm := vecNormSq_polarizeVec hbeta (φ (s * x) (beta * t))
    rw [darbouxFieldU_def, darbouxStepU_def, hnorm, polarizeVec_zero, polarizeVec_one, hs_def]
    simp only [polarizeFieldU, scalarDarbouxField, star_mul, star_div₀, hstar_s, hstar_a]
    rw [hs_def]
    generalize φ (s * x) (beta * t) = v
    field_simp [hs_ne]
  · funext x t
    have hnorm := vecNormSq_polarizeVec hbeta (φ (s * x) (beta * t))
    rw [darbouxFieldV_def, darbouxStepV_def, hnorm, polarizeVec_zero, polarizeVec_two, hs_def]
    simp only [polarizeFieldV, scalarDarbouxField, star_mul, star_div₀, hstar_s, hstar_b]
    rw [hs_def]
    generalize φ (s * x) (beta * t) = v
    field_simp [hs_ne]

private lemma darbouxMatrixAtBase_polarize {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    {φ : ℂ × ℂ} (hφ : ‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 ≠ 0) (ψ : ℂ × ℂ) (lam1 : ℂ) :
    let s : ℂ := (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
    darbouxMatrixAtBase (polarizeVec a b φ) (s * lam1) *ᵥ polarizeVec a b ψ =
      polarizeVec a b (s • scalarDarbouxAtBase φ lam1 ψ) := by
  intro s
  have hs_real : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hs_sq_c : s ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    dsimp [s]; exact_mod_cast hs_real
  have hs_def : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = s := rfl
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h] at hs_sq_c
    have h0 : a ^ 2 + b ^ 2 = 0 := by
      have : ((0 : ℝ) : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination hs_sq_c
      exact (Complex.ofReal_injective this).symm
    exact hbeta h0
  have hstar_s : star s = s := Complex.conj_ofReal _
  have hstar_a : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hstar_b : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
  have hnorm := vecNormSq_polarizeVec hbeta φ
  have hnorm1 : ((‖φ.1‖ : ℂ) ^ 2) = φ.1 * (starRingEnd ℂ) φ.1 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hnorm2 : ((‖φ.2‖ : ℂ) ^ 2) = φ.2 * (starRingEnd ℂ) φ.2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hφc : (‖φ.1‖ : ℂ) ^ 2 + (‖φ.2‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hφ
  ext i
  fin_cases i
  · rw [darbouxMatrixAtBase_def, darbouxMatrix_def]
    simp only [rankOneProj_apply, hnorm, scalarDarbouxAtBase, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_eta,
      Fin.isValue, polarizeVec_zero, polarizeVec_one, polarizeVec_two, Prod.smul_fst, smul_eq_mul,
      star_mul, star_div₀, hs_def, hstar_s, hstar_a, hstar_b]
    norm_num
    field_simp [hs_ne, hφc]
    rw [hs_sq_c, hnorm1, hnorm2]; ring
  · rw [darbouxMatrixAtBase_def, darbouxMatrix_def]
    simp only [rankOneProj_apply, hnorm, scalarDarbouxAtBase, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.mk_one,
      Fin.isValue, polarizeVec_zero, polarizeVec_one, polarizeVec_two, Prod.smul_snd, smul_eq_mul,
      star_mul, star_div₀, hs_def, hstar_s, hstar_a, hstar_b]
    norm_num
    field_simp [hs_ne, hφc]
    rw [hs_sq_c, hnorm1, hnorm2]; ring
  · rw [darbouxMatrixAtBase_def, darbouxMatrix_def]
    simp only [rankOneProj_apply, hnorm, scalarDarbouxAtBase, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceFinMk, Fin.isValue, polarizeVec_zero, polarizeVec_one, polarizeVec_two,
      Prod.smul_snd, smul_eq_mul, star_mul, star_div₀, hs_def, hstar_s, hstar_a, hstar_b]
    norm_num
    field_simp [hs_ne, hφc]
    rw [hs_sq_c, hnorm1, hnorm2]; ring

private lemma polarizeVec_add (a b : ℝ) (φ ψ : ℂ × ℂ) :
    polarizeVec a b (φ + ψ) = polarizeVec a b φ + polarizeVec a b ψ := by
  ext i
  fin_cases i <;> simp [polarizeVec] <;> ring

private lemma polarizeVec_smul (a b : ℝ) (c : ℂ) (φ : ℂ × ℂ) :
    polarizeVec a b (c • φ) = c • polarizeVec a b φ := by
  ext i
  fin_cases i <;> simp [polarizeVec] <;> ring

private lemma iteratedGeneralizedDarboux_succ_eq (u0 v0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) (k : ℕ) :
    iteratedGeneralizedDarboux u0 v0 lam1 R_jet (k + 1) =
      let prev := iteratedGeneralizedDarboux u0 v0 lam1 R_jet k
      (darbouxFieldU prev.1 lam1 (prev.2.2 0), darbouxFieldV prev.2.1 lam1 (prev.2.2 0),
        darbouxStepJet lam1 prev.2.2) := rfl

/-- Exact reduction of `N`-step `iteratedGeneralizedDarboux` on `(planeWaveU a b, planeWaveV a b)`
to the unit-amplitude scalar hierarchy `scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet` at every
point `(x, t)` where the intermediate base spinors `j < k` are nonzero. -/
theorem iteratedGeneralizedDarboux_polarize {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (lam1 : ℂ) (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ) :
    ∀ (k : ℕ) (x t : ℝ),
      let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let beta : ℝ := a ^ 2 + b ^ 2
      let stM := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b)
        ((s : ℂ) * lam1) (polarizeJet a b φ_jet) k
      let stS := scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet k
      (∀ j < k,
        let φ0 := (scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet j).2 0 (s * x) (beta * t)
        ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0) →
      stM.1 x t = polarizeFieldU a b stS.1 x t ∧
      stM.2.1 x t = polarizeFieldV a b stS.1 x t ∧
      ∀ m : ℕ, stM.2.2 m x t = polarizeVec a b (((s : ℂ)⁻¹ ^ m) • stS.2 m (s * x) (beta * t))
  | 0, x, t => by
    intro s beta stM stS _
    have h0 := polarizeField_unitPlaneWave a b
    refine ⟨?_, ?_, fun m ↦ ?_⟩
    · simp only [stM, stS, iteratedGeneralizedDarboux_zero, scalarIteratedDarboux]
      exact congrFun (congrFun h0.1.symm x) t
    · simp only [stM, stS, iteratedGeneralizedDarboux_zero, scalarIteratedDarboux]
      exact congrFun (congrFun h0.2.symm x) t
    · simp [stM, stS, iteratedGeneralizedDarboux_zero, scalarIteratedDarboux, polarizeJet, s, beta]
  | k + 1, x, t => by
    intro s beta stM stS hnondeg
    have ih := iteratedGeneralizedDarboux_polarize hbeta lam1 φ_jet k x t
      (fun j hj ↦ hnondeg j (Nat.lt_succ_of_lt hj))
    rcases ih with ⟨ihU, ihV, ihJ⟩
    have ihJ0 :
        (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b)
          ((s : ℂ) * lam1) (polarizeJet a b φ_jet) k).2.2 0 x t =
        polarizeVec a b
          ((scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet k).2 0 (s * x) (beta * t)) := by
      simpa using ihJ 0
    have hfield := darbouxField_polarize hbeta
      (scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet k).1 lam1
      ((scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet k).2 0)
    dsimp only at hfield
    refine ⟨?_, ?_, fun m ↦ ?_⟩
    · dsimp only [stM, stS, scalarIteratedDarboux]
      rw [iteratedGeneralizedDarboux_succ_eq]
      dsimp only
      rw [darbouxFieldU_def, ihU, ihJ0, ← congrFun (congrFun hfield.1 x) t, darbouxFieldU_def]
    · dsimp only [stM, stS, scalarIteratedDarboux]
      rw [iteratedGeneralizedDarboux_succ_eq]
      dsimp only
      rw [darbouxFieldV_def, ihV, ihJ0, ← congrFun (congrFun hfield.2 x) t, darbouxFieldV_def]
    · dsimp only [stM, stS, scalarIteratedDarboux]
      rw [iteratedGeneralizedDarboux_succ_eq]
      dsimp only [darbouxStepJet_def, scalarDarbouxStepJet]
      rw [ihJ m, ihJ (m + 1), ihJ0]
      let Jk := (scalarIteratedDarboux unitPlaneWaveU lam1 φ_jet k).2
      have hs_ne : (s : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr fun h ↦ hbeta ?_
        have hs0 : s ^ 2 = 0 := by rw [h]; ring
        have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        linarith
      rw [polarizeVec_smul a b ((s : ℂ)⁻¹ ^ (m + 1)), Matrix.mulVec_smul,
        darbouxMatrixAtBase_polarize hbeta (hnondeg k (Nat.lt_succ_self k)),
        ← polarizeVec_smul, ← polarizeVec_add, smul_add, smul_smul]
      congr 2
      have hexp : (s : ℂ)⁻¹ ^ (m + 1) * (s : ℂ) = (s : ℂ)⁻¹ ^ m := by
        rw [pow_succ]
        field_simp [hs_ne]
      refine Prod.ext ?_ ?_
      · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination
          (scalarDarbouxAtBase (Jk 0 (s * x) (beta * t)) lam1 (Jk (m + 1) (s * x) (beta * t))).1 *
            hexp
      · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination
          (scalarDarbouxAtBase (Jk 0 (s * x) (beta * t)) lam1 (Jk (m + 1) (s * x) (beta * t))).2 *
            hexp

/-! ### Analytic `3`-Jet at `λ₁ = (2/3)i` Generating Higher-Order Rogue Waves -/

/-- Polynomial envelope `(p₀[m], p₁[m])` (`m = 0, 1, 2`) extracted from the square-root-free
expansion of Equation (30) at `λ = (2/3)i (1 + z)`. -/
@[expose] noncomputable def scalarRoguePoly (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) : ℂ × ℂ :=
  let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
  let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
  let W2 : ℂ := (c2 : ℂ) + I * (d2 : ℂ)
  let e1 : ℂ := ((X : ℂ) + 2 * I * (T : ℂ)) / 3
  let e2 : ℂ := I * (T : ℂ) / 3
  let mu1 : ℂ := 2 * W0 ^ 2
  let mu2 : ℂ := W0 ^ 2 + 4 * W0 * W1
  let C0 : ℂ := 1
  let C1 : ℂ := mu1 / 2
  let C2 : ℂ := mu2 / 2 + mu1 ^ 2 / 24
  let B0 : ℂ := 2 * W0
  let B1 : ℂ := W0 + 2 * W1
  let B2 : ℂ := W1 + 2 * W2
  let S0 : ℂ := 1
  let S1 : ℂ := mu1 / 6
  let S2 : ℂ := mu2 / 6 + mu1 ^ 2 / 120
  let D0 : ℂ := B0 * S0
  let D1 : ℂ := B0 * S1 + B1 * S0
  let D2 : ℂ := B0 * S2 + B1 * S1 + B2 * S0
  let E0 : ℂ := 1
  let E1 : ℂ := e1
  let E2 : ℂ := e2 + e1 ^ 2 / 2
  match m with
  | 0 => (E0 * (C0 + D0), E0 * (-C0 + D0))
  | 1 => (E0 * (C1 + D1) + E1 * (C0 + D0), E0 * (-C1 + D1) + E1 * (-C0 + D0))
  | _ => (E0 * (C2 + D2) + E1 * (C1 + D1) + E2 * (C0 + D0),
          E0 * (-C2 + D2) + E1 * (-C1 + D1) + E2 * (-C0 + D0))

/-- Analytic Lax `3`-jet `φ^{[m]}(X, T)` (`m = 0, 1, 2`) at `λ₁ = (2/3)i` for `unitPlaneWaveU`,
rescaled from `z^m` to `δ^m` via `z = (3 / (2i)) δ` (Equations (30)–(31) and Appendix). -/
@[expose] noncomputable def scalarRogueJet (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) : ℂ × ℂ :=
  let scale : ℂ := ((3 / (2 * I)) ^ m) * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
  let p := scalarRoguePoly c1 d1 c2 d2 m X T
  (scale * p.1 * Complex.exp (I * (T : ℂ) / 2),
   scale * p.2 * Complex.exp (-I * (T : ℂ) / 2))

/-- Leading polynomial values `scalarRoguePoly c1 d1 c2 d2 0 X T = (2X + 2iT + 1, 2X + 2iT - 1)`. -/
theorem scalarRoguePoly_zero (c1 d1 c2 d2 : ℝ) (X T : ℝ) :
    scalarRoguePoly c1 d1 c2 d2 0 X T =
      (2 * (X : ℂ) + 2 * I * (T : ℂ) + 1, 2 * (X : ℂ) + 2 * I * (T : ℂ) - 1) := by
  ext <;> simp [scalarRoguePoly] <;> ring

private lemma hasDerivAt_scalarRoguePoly_X (c1 d1 c2 d2 : ℝ) (m : ℕ) (hm : m < 3) (X T : ℝ) :
    let p := scalarRoguePoly c1 d1 c2 d2
    let dp1 := (p m X T).1 - (p m X T).2 + (if 1 ≤ m then (4 / 3 : ℂ) * (p (m - 1) X T).1 else 0)
    let dp2 := (p m X T).1 - (p m X T).2 - (if 1 ≤ m then (2 / 3 : ℂ) * (p (m - 1) X T).2 else 0)
    HasDerivAt (fun Y ↦ (p m Y T).1) dp1 X ∧
    HasDerivAt (fun Y ↦ (p m Y T).2) dp2 X := by
  intro p dp1 dp2
  have hY : HasDerivAt (fun Y : ℝ ↦ (Y : ℂ)) 1 X := Complex.ofRealCLM.hasDerivAt
  let W0f : ℝ → ℂ := fun Y ↦ (Y : ℂ) + I * (T : ℂ)
  let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
  let W2 : ℂ := (c2 : ℂ) + I * (d2 : ℂ)
  have hW0 : HasDerivAt W0f 1 X := by simpa [W0f] using hY.add_const (I * (T : ℂ))
  let e1f : ℝ → ℂ := fun Y ↦ ((Y : ℂ) + 2 * I * (T : ℂ)) / 3
  have he1 : HasDerivAt e1f (1 / 3 : ℂ) X := by
    simpa [e1f] using (hY.add_const (2 * I * (T : ℂ))).div_const 3
  let mu1f : ℝ → ℂ := fun Y ↦ 2 * W0f Y ^ 2
  have hmu1 : HasDerivAt mu1f (4 * W0f X) X := by
    have h := (hW0.pow 2).const_mul (2 : ℂ)
    refine h.congr_deriv ?_; simp [W0f]; ring
  let mu2f : ℝ → ℂ := fun Y ↦ W0f Y ^ 2 + 4 * W0f Y * W1
  have hmu2 : HasDerivAt mu2f (2 * W0f X + 4 * W1) X := by
    have h := (hW0.pow 2).add ((hW0.const_mul (4 : ℂ)).mul_const W1)
    refine h.congr_deriv ?_; simp [W0f]
  have hC1 : HasDerivAt (fun Y ↦ mu1f Y / 2) ((4 * W0f X) / 2) X := hmu1.div_const 2
  have hC2 : HasDerivAt (fun Y ↦ mu2f Y / 2 + mu1f Y ^ 2 / 24)
      ((2 * W0f X + 4 * W1) / 2 + (2 * mu1f X * (4 * W0f X)) / 24) X := by
    have h := (hmu2.div_const 2).add ((hmu1.pow 2).div_const 24)
    refine h.congr_deriv ?_; ring
  let B0f : ℝ → ℂ := fun Y ↦ 2 * W0f Y
  let B1f : ℝ → ℂ := fun Y ↦ W0f Y + 2 * W1
  let B2 : ℂ := W1 + 2 * W2
  have hB0 : HasDerivAt B0f 2 X := by simpa [B0f] using hW0.const_mul (2 : ℂ)
  have hB1 : HasDerivAt B1f 1 X := by simpa [B1f] using hW0.add_const (2 * W1)
  let S1f : ℝ → ℂ := fun Y ↦ mu1f Y / 6
  let S2f : ℝ → ℂ := fun Y ↦ mu2f Y / 6 + mu1f Y ^ 2 / 120
  have hS1 : HasDerivAt S1f ((4 * W0f X) / 6) X := hmu1.div_const 6
  have hS2 : HasDerivAt S2f ((2 * W0f X + 4 * W1) / 6 + (2 * mu1f X * (4 * W0f X)) / 120) X := by
    have h := (hmu2.div_const 6).add ((hmu1.pow 2).div_const 120)
    refine h.congr_deriv ?_; ring
  let D0f : ℝ → ℂ := fun Y ↦ B0f Y * 1
  let D1f : ℝ → ℂ := fun Y ↦ B0f Y * S1f Y + B1f Y * 1
  let D2f : ℝ → ℂ := fun Y ↦ B0f Y * S2f Y + B1f Y * S1f Y + B2 * 1
  have hD0 : HasDerivAt D0f 2 X := by simpa [D0f] using hB0.mul_const (1 : ℂ)
  have hD1 : HasDerivAt D1f (2 * S1f X + B0f X * ((4 * W0f X) / 6) + 1) X := by
    have h := (hB0.mul hS1).add (hB1.mul_const (1 : ℂ))
    refine h.congr_deriv ?_; ring
  have hD2 : HasDerivAt D2f
      (2 * S2f X + B0f X * ((2 * W0f X + 4 * W1) / 6 + (2 * mu1f X * (4 * W0f X)) / 120) +
        (1 * S1f X + B1f X * ((4 * W0f X) / 6))) X := by
    have h := ((hB0.mul hS2).add (hB1.mul hS1)).add_const (B2 * 1)
    refine h.congr_deriv ?_; ring
  let E2f : ℝ → ℂ := fun Y ↦ I * (T : ℂ) / 3 + e1f Y ^ 2 / 2
  have hE2 : HasDerivAt E2f ((2 * e1f X * (1 / 3 : ℂ)) / 2) X := by
    have h := ((he1.pow 2).div_const 2).const_add (I * (T : ℂ) / 3)
    refine h.congr_deriv ?_; ring
  cases m with
  | zero =>
    constructor
    · have hfn : (fun Y ↦ (p 0 Y T).1) = fun y ↦ 1 * (1 + D0f y) := by funext Y; rfl
      rw [hfn]
      refine ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ)).congr_deriv ?_
      simp [dp1, p, scalarRoguePoly]; ring
    · have hfn : (fun Y ↦ (p 0 Y T).2) = fun y ↦ 1 * (-1 + D0f y) := by funext Y; rfl
      rw [hfn]
      refine ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ)).congr_deriv ?_
      simp [dp2, p, scalarRoguePoly]; ring
  | succ m =>
    cases m with
    | zero =>
      have hP1 := ((hC1.add hD1).const_mul (1 : ℂ)).add
            (he1.mul ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ)))
      have hM1 := (((hC1.neg).add hD1).const_mul (1 : ℂ)).add
            (he1.mul ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ)))
      constructor
      · have hfn : (fun Y ↦ (p 1 Y T).1) =
            fun y ↦ 1 * (mu1f y / 2 + D1f y) + e1f y * (1 * (1 + D0f y)) := by
          funext Y
          simp [p, scalarRoguePoly, D1f, D0f, S1f, B0f, B1f, mu1f, e1f, W0f, W1]
        rw [hfn]
        refine hP1.congr_deriv ?_
        simp [dp1, p, scalarRoguePoly, D0f, S1f, B0f, mu1f, e1f, W0f]; ring
      · have hfn : (fun Y ↦ (p 1 Y T).2) =
            fun y ↦ 1 * (-(mu1f y / 2) + D1f y) + e1f y * (1 * (-1 + D0f y)) := by
          funext Y
          simp [p, scalarRoguePoly, D1f, D0f, S1f, B0f, B1f, mu1f, e1f, W0f, W1]
        rw [hfn]
        refine hM1.congr_deriv ?_
        simp [dp2, p, scalarRoguePoly, D0f, S1f, B0f, mu1f, e1f, W0f]; ring
    | succ m =>
      cases m with
      | zero =>
        have hP2 := (((hC2.add hD2).const_mul (1 : ℂ)).add
              ((he1.mul (hC1.add hD1)).add
                (hE2.mul ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ)))))
        have hM2 := ((((hC2.neg).add hD2).const_mul (1 : ℂ)).add
              ((he1.mul ((hC1.neg).add hD1)).add
                (hE2.mul ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ)))))
        constructor
        · have hfn : (fun Y ↦ (p 2 Y T).1) =
              fun y ↦ 1 * (mu2f y / 2 + mu1f y ^ 2 / 24 + D2f y) +
                (e1f y * (mu1f y / 2 + D1f y) + E2f y * (1 * (1 + D0f y))) := by
            funext Y
            simp [p, scalarRoguePoly, D2f, D1f, D0f, S2f, S1f, B0f, B1f, B2, mu2f, mu1f, E2f, e1f,
              W0f, W1]
            ring
          rw [hfn]
          refine hP2.congr_deriv ?_
          simp [dp1, p, scalarRoguePoly, D0f, S2f, S1f, B0f, B1f, mu2f, mu1f, e1f, W0f, W1]
          ring
        · have hfn : (fun Y ↦ (p 2 Y T).2) =
              fun y ↦ 1 * (-(mu2f y / 2 + mu1f y ^ 2 / 24) + D2f y) +
                (e1f y * (-(mu1f y / 2) + D1f y) + E2f y * (1 * (-1 + D0f y))) := by
            funext Y
            simp [p, scalarRoguePoly, D2f, D1f, D0f, S2f, S1f, B0f, B1f, B2, mu2f, mu1f, E2f, e1f,
              W0f, W1]
            ring
          rw [hfn]
          refine hM2.congr_deriv ?_
          simp [dp2, p, scalarRoguePoly, D0f, S2f, S1f, B0f, B1f, mu2f, mu1f, e1f, W0f, W1]
          ring
      | succ m => omega

private lemma hasDerivAt_scalarRoguePoly_T (c1 d1 c2 d2 : ℝ) (m : ℕ) (hm : m < 3) (X T : ℝ) :
    let p := scalarRoguePoly c1 d1 c2 d2
    let dp1 := I * ((p m X T).1 - (p m X T).2) +
      (if 1 ≤ m then I * ((8 / 3 : ℂ) * (p (m - 1) X T).1 - (p (m - 1) X T).2) else 0) +
      (if 2 ≤ m then I * (4 / 3 : ℂ) * (p (m - 2) X T).1 else 0)
    let dp2 := I * ((p m X T).1 - (p m X T).2) +
      (if 1 ≤ m then I * ((p (m - 1) X T).1 - (4 / 3 : ℂ) * (p (m - 1) X T).2) else 0) -
      (if 2 ≤ m then I * (2 / 3 : ℂ) * (p (m - 2) X T).2 else 0)
    HasDerivAt (fun S ↦ (p m X S).1) dp1 T ∧
    HasDerivAt (fun S ↦ (p m X S).2) dp2 T := by
  intro p dp1 dp2
  have hS : HasDerivAt (fun S : ℝ ↦ (S : ℂ)) 1 T := Complex.ofRealCLM.hasDerivAt
  let W0f : ℝ → ℂ := fun S ↦ (X : ℂ) + I * (S : ℂ)
  let W1f : ℝ → ℂ := fun S ↦ I * (S : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
  let W2 : ℂ := (c2 : ℂ) + I * (d2 : ℂ)
  have hW0 : HasDerivAt W0f I T := by
    have h := (hS.const_mul I).const_add (X : ℂ)
    refine h.congr_deriv ?_; ring
  have hW1 : HasDerivAt W1f I T := by
    have h := ((hS.const_mul I).add_const (c1 : ℂ)).add_const (I * (d1 : ℂ))
    refine h.congr_deriv ?_; ring
  let e1f : ℝ → ℂ := fun S ↦ ((X : ℂ) + 2 * I * (S : ℂ)) / 3
  let e2f : ℝ → ℂ := fun S ↦ I * (S : ℂ) / 3
  have he1 : HasDerivAt e1f ((2 * I) / 3) T := by
    have h := ((hS.const_mul (2 * I)).const_add (X : ℂ)).div_const 3
    refine h.congr_deriv ?_; ring
  have he2 : HasDerivAt e2f (I / 3) T := by
    have h := (hS.const_mul I).div_const 3
    refine h.congr_deriv ?_; ring
  let mu1f : ℝ → ℂ := fun S ↦ 2 * W0f S ^ 2
  let dmu1 : ℂ := 4 * W0f T * I
  have hmu1 : HasDerivAt mu1f dmu1 T := by
    have h := (hW0.pow 2).const_mul (2 : ℂ)
    refine h.congr_deriv ?_; simp [dmu1]; ring
  let mu2f : ℝ → ℂ := fun S ↦ W0f S ^ 2 + 4 * W0f S * W1f S
  let dmu2 : ℂ := 2 * W0f T * I + 4 * I * W1f T + 4 * W0f T * I
  have hmu2 : HasDerivAt mu2f dmu2 T := by
    have h := (hW0.pow 2).add ((hW0.const_mul (4 : ℂ)).mul hW1)
    refine h.congr_deriv ?_; simp [dmu2]; ring
  have hC1 : HasDerivAt (fun S ↦ mu1f S / 2) (dmu1 / 2) T := hmu1.div_const 2
  have hC2 : HasDerivAt (fun S ↦ mu2f S / 2 + mu1f S ^ 2 / 24)
      (dmu2 / 2 + (2 * mu1f T * dmu1) / 24) T := by
    have h := (hmu2.div_const 2).add ((hmu1.pow 2).div_const 24)
    refine h.congr_deriv ?_; ring
  let B0f : ℝ → ℂ := fun S ↦ 2 * W0f S
  let B1f : ℝ → ℂ := fun S ↦ W0f S + 2 * W1f S
  let B2f : ℝ → ℂ := fun S ↦ W1f S + 2 * W2
  have hB0 : HasDerivAt B0f (2 * I) T := by simpa [B0f] using hW0.const_mul (2 : ℂ)
  have hB1 : HasDerivAt B1f (3 * I) T := by
    have h := hW0.add (hW1.const_mul (2 : ℂ))
    refine h.congr_deriv ?_; ring
  have hB2 : HasDerivAt B2f I T := by simpa [B2f] using hW1.add_const (2 * W2)
  let S1f : ℝ → ℂ := fun S ↦ mu1f S / 6
  let S2f : ℝ → ℂ := fun S ↦ mu2f S / 6 + mu1f S ^ 2 / 120
  let dS1 : ℂ := dmu1 / 6
  let dS2 : ℂ := dmu2 / 6 + (2 * mu1f T * dmu1) / 120
  have hS1 : HasDerivAt S1f dS1 T := hmu1.div_const 6
  have hS2 : HasDerivAt S2f dS2 T := by
    have h := (hmu2.div_const 6).add ((hmu1.pow 2).div_const 120)
    refine h.congr_deriv ?_; simp [dS2]
  let D0f : ℝ → ℂ := fun S ↦ B0f S * 1
  let D1f : ℝ → ℂ := fun S ↦ B0f S * S1f S + B1f S * 1
  let D2f : ℝ → ℂ := fun S ↦ B0f S * S2f S + B1f S * S1f S + B2f S * 1
  have hD0 : HasDerivAt D0f (2 * I) T := by
    have h := hB0.mul_const (1 : ℂ)
    refine h.congr_deriv ?_; ring
  have hD1 : HasDerivAt D1f ((2 * I) * S1f T + B0f T * dS1 + 3 * I) T := by
    have h := (hB0.mul hS1).add (hB1.mul_const (1 : ℂ))
    refine h.congr_deriv ?_; ring
  have hD2 : HasDerivAt D2f
      (((2 * I) * S2f T + B0f T * dS2) + ((3 * I) * S1f T + B1f T * dS1) + I) T := by
    have h := ((hB0.mul hS2).add (hB1.mul hS1)).add (hB2.mul_const (1 : ℂ))
    refine h.congr_deriv ?_; ring
  let E2f : ℝ → ℂ := fun S ↦ e2f S + e1f S ^ 2 / 2
  have hE2 : HasDerivAt E2f (I / 3 + (2 * e1f T * ((2 * I) / 3)) / 2) T := by
    have h := he2.add ((he1.pow 2).div_const 2)
    refine h.congr_deriv ?_; ring
  cases m with
  | zero =>
    constructor
    · refine ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ)).congr_deriv ?_
      simp [dp1, p, scalarRoguePoly]; ring
    · refine ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ)).congr_deriv ?_
      simp [dp2, p, scalarRoguePoly]; ring
  | succ m =>
    cases m with
    | zero =>
      have hP1 := ((hC1.add hD1).const_mul (1 : ℂ)).add
            ((he1.mul ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ))))
      have hM1 := (((hC1.neg).add hD1).const_mul (1 : ℂ)).add
            ((he1.mul ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ))))
      constructor
      · have hfn : (fun S ↦ (p 1 X S).1) =
              fun y ↦ 1 * (mu1f y / 2 + D1f y) + e1f y * (1 * (1 + D0f y)) := by
            funext S
            simp [p, scalarRoguePoly, D1f, D0f, S1f, B0f, B1f, mu1f, e1f, W0f, W1f]
        rw [hfn]
        refine hP1.congr_deriv ?_
        simp [dp1, p, scalarRoguePoly, D0f, S1f, dS1, dmu1, B0f, mu1f, e1f, W0f]
        ring
      · have hfn : (fun S ↦ (p 1 X S).2) =
              fun y ↦ 1 * (-(mu1f y / 2) + D1f y) + e1f y * (1 * (-1 + D0f y)) := by
            funext S
            simp [p, scalarRoguePoly, D1f, D0f, S1f, B0f, B1f, mu1f, e1f, W0f, W1f]
        rw [hfn]
        refine hM1.congr_deriv ?_
        simp [dp2, p, scalarRoguePoly, D0f, S1f, dS1, dmu1, B0f, mu1f, e1f, W0f]
        ring
    | succ m =>
      cases m with
      | zero =>
        have hP2 := (((hC2.add hD2).const_mul (1 : ℂ)).add
              ((he1.mul (hC1.add hD1)).add
                (hE2.mul ((hD0.const_add (1 : ℂ)).const_mul (1 : ℂ)))))
        have hM2 := ((((hC2.neg).add hD2).const_mul (1 : ℂ)).add
              ((he1.mul ((hC1.neg).add hD1)).add
                (hE2.mul ((hD0.const_add (-1 : ℂ)).const_mul (1 : ℂ)))))
        constructor
        · have hfn : (fun S ↦ (p 2 X S).1) =
              fun y ↦ 1 * (mu2f y / 2 + mu1f y ^ 2 / 24 + D2f y) +
                (e1f y * (mu1f y / 2 + D1f y) + E2f y * (1 * (1 + D0f y))) := by
            funext S
            simp [p, scalarRoguePoly, D2f, D1f, D0f, S2f, S1f, B0f, B1f, B2f, mu2f, mu1f, E2f, e2f,
              e1f, W0f, W1f, W2]
            ring
          rw [hfn]
          refine hP2.congr_deriv ?_
          simp [dp1, p, scalarRoguePoly, D1f, D0f, S2f, S1f, dS2, dS1, dmu2, dmu1, B0f, B1f,
            mu2f, mu1f, E2f, e2f, e1f, W0f, W1f]
          ring
        · have hfn : (fun S ↦ (p 2 X S).2) =
              fun y ↦ 1 * (-(mu2f y / 2 + mu1f y ^ 2 / 24) + D2f y) +
                (e1f y * (-(mu1f y / 2) + D1f y) + E2f y * (1 * (-1 + D0f y))) := by
            funext S
            simp [p, scalarRoguePoly, D2f, D1f, D0f, S2f, S1f, B0f, B1f, B2f, mu2f, mu1f, E2f, e2f,
              e1f, W0f, W1f, W2]
            ring
          rw [hfn]
          refine hM2.congr_deriv ?_
          simp [dp2, p, scalarRoguePoly, D1f, D0f, S2f, S1f, dS2, dS1, dmu2, dmu1, B0f, B1f,
            mu2f, mu1f, E2f, e2f, e1f, W0f, W1f]
          ring
      | succ m => omega

private lemma laxVFirstOrder_eq (u v : ℝ → ℝ → ℂ) (lam1 : ℂ) (x t : ℝ) :
    laxVFirstOrder u v lam1 x t =
      (3 * lam1) • matrixE + (3 / 2 : ℂ) • potentialQ (u x t) (v x t) := rfl

private lemma laxVSecondOrder_eq : laxVSecondOrder = (3 / 2 : ℂ) • matrixE := rfl

/-- The polarized `3`-jet `polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2)` satisfies the exact
Manakov Lax jet equations `IsManakovLaxJetAt` at `(unitPlaneWaveU, 0)` and `λ₁ = (2/3)i`. -/
theorem isManakovLaxJetAt_scalarRogueJet (c1 d1 c2 d2 : ℝ) (X T : ℝ) :
    IsManakovLaxJetAt unitPlaneWaveU 0 ((2 / 3 : ℂ) * I)
      (polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2)) 3 X T := by
  rw [isManakovLaxJetAt_iff]
  intro m hm
  let q : ℕ → ℂ := fun k ↦ (3 / (2 * I)) ^ k
  let ex : ℝ → ℝ → ℂ := fun Y S ↦ Complex.exp (((Y : ℂ) + I * (S : ℂ)) / 3)
  let ep : ℝ → ℂ := fun S ↦ Complex.exp (I * (S : ℂ) / 2)
  let em : ℝ → ℂ := fun S ↦ Complex.exp (-I * (S : ℂ) / 2)
  have hY : HasDerivAt (fun Y : ℝ ↦ (Y : ℂ)) 1 X := Complex.ofRealCLM.hasDerivAt
  have hS : HasDerivAt (fun S : ℝ ↦ (S : ℂ)) 1 T := Complex.ofRealCLM.hasDerivAt
  have hex_X : HasDerivAt (fun Y ↦ ex Y T) (ex X T / 3) X := by
    have hlin : HasDerivAt (fun Y : ℝ ↦ ((Y : ℂ) + I * (T : ℂ)) / 3) (1 / 3) X :=
      (hY.add_const (I * (T : ℂ))).div_const 3
    have hcomp := (Complex.hasDerivAt_exp (((X : ℂ) + I * (T : ℂ)) / 3)).comp X hlin
    refine hcomp.congr_deriv ?_
    simp [ex]; ring
  have hex_T : HasDerivAt (fun S ↦ ex X S) (I * ex X T / 3) T := by
    have hlin : HasDerivAt (fun S : ℝ ↦ ((X : ℂ) + I * (S : ℂ)) / 3) (I / 3) T := by
      have h := ((hS.const_mul I).const_add (X : ℂ)).div_const 3
      refine h.congr_deriv ?_; ring
    have hcomp := (Complex.hasDerivAt_exp (((X : ℂ) + I * (T : ℂ)) / 3)).comp T hlin
    refine hcomp.congr_deriv ?_
    simp [ex]; ring
  have hep_T : HasDerivAt ep (I / 2 * ep T) T := by
    have hlin : HasDerivAt (fun S : ℝ ↦ I * (S : ℂ) / 2) (I / 2) T := by
      have h := (hS.const_mul I).div_const 2
      refine h.congr_deriv ?_; ring
    have hcomp := (Complex.hasDerivAt_exp (I * (T : ℂ) / 2)).comp T hlin
    refine hcomp.congr_deriv ?_
    simp [ep]; ring
  have hem_T : HasDerivAt em (-I / 2 * em T) T := by
    have hlin : HasDerivAt (fun S : ℝ ↦ -I * (S : ℂ) / 2) (-I / 2) T := by
      have h := (hS.const_mul (-I)).div_const 2
      refine h.congr_deriv ?_; ring
    have hcomp := (Complex.hasDerivAt_exp (-I * (T : ℂ) / 2)).comp T hlin
    refine hcomp.congr_deriv ?_
    simp [em]; ring
  have hR0 (k : ℕ) (Y S : ℝ) :
      polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) k Y S 0 =
        q k * ex Y S * (scalarRoguePoly c1 d1 c2 d2 k Y S).1 * ep S := by
    simp [polarizeJet, polarizeVec_zero, scalarRogueJet, q, ex, ep]
  have hR1 (k : ℕ) (Y S : ℝ) :
      polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) k Y S 1 =
        q k * ex Y S * (scalarRoguePoly c1 d1 c2 d2 k Y S).2 * em S := by
    simp [polarizeJet, polarizeVec_one, scalarRogueJet, q, ex, em]
  have hR2 (k : ℕ) (Y S : ℝ) :
      polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) k Y S 2 = 0 := by
    simp [polarizeJet, polarizeVec_two, scalarRogueJet]
  have hpx_unit : partialX unitPlaneWaveU = fun _ _ ↦ 0 := by
    funext Y S
    rw [partialX_def]
    exact (hasDerivAt_const Y (unitPlaneWaveU Y S)).deriv
  have hexp_ep_em : unitPlaneWaveU X T * em T = ep T := by
    simp only [unitPlaneWaveU, ep, em, ← Complex.exp_add]
    congr 1; ring
  have hexp_star_ep : star (unitPlaneWaveU X T) * ep T = em T := by
    have hstar : star (unitPlaneWaveU X T) = Complex.exp (-I * (T : ℂ)) := by
      simp only [unitPlaneWaveU, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
    rw [hstar]
    simp only [ep, em, ← Complex.exp_add]
    congr 1; ring
  have hq_step (k : ℕ) (hk : 1 ≤ k) : q (k - 1) = q k * (2 * I / 3) := by
    cases k with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel, q, pow_succ]
      have h2i : (2 : ℂ) * I ≠ 0 := by norm_num [I_ne_zero]
      field_simp [h2i]
  have hq_step2 (k : ℕ) (hk : 2 ≤ k) : q (k - 2) = q k * (-4 / 9 : ℂ) := by
    have hk1 : 1 ≤ k := by omega
    have hk2 : 1 ≤ k - 1 := by omega
    have h1 := hq_step k hk1
    have h2 := hq_step (k - 1) hk2
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at h2
    rw [h2, h1]
    calc
      q k * (2 * I / 3) * (2 * I / 3) = q k * (4 / 9 : ℂ) * I ^ 2 := by ring
      _ = q k * (-4 / 9 : ℂ) := by rw [I_sq]; ring
  have hdpX := hasDerivAt_scalarRoguePoly_X c1 d1 c2 d2 m hm X T
  have hdpT := hasDerivAt_scalarRoguePoly_T c1 d1 c2 d2 m hm X T
  dsimp only at hdpX hdpT
  constructor
  · intro i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]
      have hd := (((hex_X.mul hdpX.1).const_mul (q m)).mul_const (ep T))
      have hfn :
          (fun Y ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m Y T 0) =
            fun Y ↦ q m * ((fun Z ↦ ex Z T) *
              fun Z ↦ (scalarRoguePoly c1 d1 c2 d2 m Z T).1) Y * ep T := by
        funext Y
        rw [hR0]
        change q m * ex Y T * (scalarRoguePoly c1 d1 c2 d2 m Y T).1 * ep T =
          q m * (ex Y T * (scalarRoguePoly c1 d1 c2 d2 m Y T).1) * ep T
        ring
      rw [hfn]
      refine hd.congr_deriv ?_
      rw [laxU_def]
      have h1 :
          unitPlaneWaveU X T *
              (q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T))) =
            q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).2 *
              (unitPlaneWaveU X T * em T))) := by ring
      split_ifs with hm1
      · suffices hgoal :
            q m * (ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).1 +
              ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
                4 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1)) * ep T =
              (2 / 3 * I) * (-2 * I) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) -
                unitPlaneWaveU X T *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                (-2 * I) * (q (m - 1) * ex X T *
                  (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, matrixE_apply, potentialQ_apply,
            hR0, hR1, hR2] using hgoal
        rw [hq_step m hm1]
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_ep_em]
        ring_nf
        rw [I_sq]
        ring
      · suffices hgoal :
            q m * (ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).1 +
              ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                (scalarRoguePoly c1 d1 c2 d2 m X T).2)) * ep T =
              (2 / 3 * I) * (-2 * I) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) -
                unitPlaneWaveU X T *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, matrixE_apply, potentialQ_apply,
            hR0, hR1, hR2] using hgoal
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_ep_em]
        ring_nf
        rw [I_sq]
        ring
    · dsimp only [Fin.mk_one, Fin.isValue]
      have hd := (((hex_X.mul hdpX.2).const_mul (q m)).mul_const (em T))
      have hfn :
          (fun Y ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m Y T 1) =
            fun Y ↦ q m * ((fun Z ↦ ex Z T) *
              fun Z ↦ (scalarRoguePoly c1 d1 c2 d2 m Z T).2) Y * em T := by
        funext Y
        rw [hR1]
        change q m * ex Y T * (scalarRoguePoly c1 d1 c2 d2 m Y T).2 * em T =
          q m * (ex Y T * (scalarRoguePoly c1 d1 c2 d2 m Y T).2) * em T
        ring
      rw [hfn]
      refine hd.congr_deriv ?_
      simp only [Complex.star_def] at hexp_star_ep
      rw [laxU_def]
      have h1 :
          (starRingEnd ℂ) (unitPlaneWaveU X T) *
              (q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T))) =
            q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 *
              ((starRingEnd ℂ) (unitPlaneWaveU X T) * ep T))) := by ring
      split_ifs with hm1
      · suffices hgoal :
            q m * (ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
              ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                (scalarRoguePoly c1 d1 c2 d2 m X T).2 -
                2 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2)) * em T =
              (starRingEnd ℂ) (unitPlaneWaveU X T) *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) +
                (2 / 3 * I) * I *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                I * (q (m - 1) * ex X T *
                  (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, matrixE_apply, potentialQ_apply,
            hR0, hR1, hR2] using hgoal
        rw [hq_step m hm1]
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_star_ep]
        ring_nf
        rw [I_sq]
        ring
      · suffices hgoal :
            q m * (ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
              ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                (scalarRoguePoly c1 d1 c2 d2 m X T).2)) * em T =
              (starRingEnd ℂ) (unitPlaneWaveU X T) *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) +
                (2 / 3 * I) * I *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, matrixE_apply, potentialQ_apply,
            hR0, hR1, hR2] using hgoal
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_star_ep]
        ring_nf
        rw [I_sq]
        ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue]
      have hfn :
          (fun Y ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m Y T 2) = fun _ ↦ 0 := by
        funext Y; exact hR2 m Y T
      rw [hfn]
      convert hasDerivAt_const X (0 : ℂ) using 1
      split_ifs <;> simp [Matrix.mulVec, dotProduct, laxU_def, matrixE_apply, potentialQ_apply, hR2]
  · intro i
    have hpx_zero : partialX (0 : ℝ → ℝ → ℂ) = fun _ _ ↦ 0 := by
      funext Y S
      rw [partialX_def]
      exact (hasDerivAt_const Y (0 : ℂ)).deriv
    have hexp_star_self : star (unitPlaneWaveU X T) * unitPlaneWaveU X T = 1 := by
      simp only [unitPlaneWaveU, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : -I * (T : ℂ) + I * (T : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]
      have hd := (((hex_T.mul hdpT.1).mul hep_T).const_mul (q m))
      have hfn :
          (fun S ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m X S 0) =
            fun S ↦ q m * (((fun Z ↦ ex X Z) *
              fun Z ↦ (scalarRoguePoly c1 d1 c2 d2 m X Z).1) * ep) S := by
        funext S
        rw [hR0]
        change q m * ex X S * (scalarRoguePoly c1 d1 c2 d2 m X S).1 * ep S =
          q m * ((ex X S * (scalarRoguePoly c1 d1 c2 d2 m X S).1) * ep S)
        ring
      rw [hfn]
      refine hd.congr_deriv ?_
      have hexp_self_star :
          unitPlaneWaveU X T * (starRingEnd ℂ) (unitPlaneWaveU X T) = 1 := by
        simpa [Complex.star_def, mul_comm] using hexp_star_self
      have hI3 : I ^ 3 = -I := by
        calc
          I ^ 3 = I ^ 2 * I := by ring
          _ = -I := by rw [I_sq]; ring
      rw [laxV_def]
      have h1 :
          unitPlaneWaveU X T *
              (q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T))) =
            q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).2 *
              (unitPlaneWaveU X T * em T))) := by ring
      split_ifs with hm1 hm2
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).1 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2) +
                      I * (8 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 -
                        (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2) +
                      I * (4 / 3) * (scalarRoguePoly c1 d1 c2 d2 (m - 2) X T).1)) * ep T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * (I / 2 * ep T)) =
              (3 / 2 * (2 / 3 * I) ^ 2 * (-2 * I) +
                (I / 2) * (unitPlaneWaveU X T * (starRingEnd ℂ) (unitPlaneWaveU X T))) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) -
                3 / 2 * (2 / 3 * I) * unitPlaneWaveU X T *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                ((3 * (2 / 3 * I)) * (-2 * I) *
                  (q (m - 1) * ex X T * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T) -
                  (3 / 2) * unitPlaneWaveU X T *
                    (q (m - 1) * ex X T *
                      (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T)) +
                (3 / 2) * (-2 * I) *
                  (q (m - 2) * ex X T *
                    (scalarRoguePoly c1 d1 c2 d2 (m - 2) X T).1 * ep T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            laxVFirstOrder_eq, laxVSecondOrder_eq, matrixE_apply, matrixSigma3_apply,
            potentialQ_apply, hpx_unit, hR0, hR1, hR2] using hgoal
        rw [hexp_self_star, hq_step m hm1, hq_step2 m hm2]
        have h2 :
            unitPlaneWaveU X T *
                (q m * (2 * I / 3) *
                  (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T))) =
              q m * (2 * I / 3) *
                (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 *
                  (unitPlaneWaveU X T * em T))) := by ring
        simp only [mul_assoc] at h1 h2 ⊢
        rw [h1, h2, hexp_ep_em]
        ring_nf
        rw [hI3]
        ring
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).1 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2) +
                      I * (8 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 -
                        (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2))) * ep T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * (I / 2 * ep T)) =
              (3 / 2 * (2 / 3 * I) ^ 2 * (-2 * I) +
                (I / 2) * (unitPlaneWaveU X T * (starRingEnd ℂ) (unitPlaneWaveU X T))) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) -
                3 / 2 * (2 / 3 * I) * unitPlaneWaveU X T *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                ((3 * (2 / 3 * I)) * (-2 * I) *
                  (q (m - 1) * ex X T * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T) -
                  (3 / 2) * unitPlaneWaveU X T *
                    (q (m - 1) * ex X T *
                      (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T)) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            laxVFirstOrder_eq, matrixE_apply, matrixSigma3_apply, potentialQ_apply, hpx_unit, hR0,
            hR1, hR2] using hgoal
        rw [hexp_self_star, hq_step m hm1]
        have h2 :
            unitPlaneWaveU X T *
                (q m * (2 * I / 3) *
                  (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T))) =
              q m * (2 * I / 3) *
                (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 *
                  (unitPlaneWaveU X T * em T))) := by ring
        simp only [mul_assoc] at h1 h2 ⊢
        rw [h1, h2, hexp_ep_em]
        ring_nf
        rw [hI3]
        ring
      · omega
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).1 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2))) * ep T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * (I / 2 * ep T)) =
              (3 / 2 * (2 / 3 * I) ^ 2 * (-2 * I) +
                (I / 2) * (unitPlaneWaveU X T * (starRingEnd ℂ) (unitPlaneWaveU X T))) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) -
                3 / 2 * (2 / 3 * I) * unitPlaneWaveU X T *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            matrixE_apply, matrixSigma3_apply, potentialQ_apply, hpx_unit, hR0, hR1, hR2] using
            hgoal
        rw [hexp_self_star]
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_ep_em]
        ring_nf
        rw [hI3]
        ring
    · dsimp only [Fin.mk_one, Fin.isValue]
      have hd := (((hex_T.mul hdpT.2).mul hem_T).const_mul (q m))
      have hfn :
          (fun S ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m X S 1) =
            fun S ↦ q m * (((fun Z ↦ ex X Z) *
              fun Z ↦ (scalarRoguePoly c1 d1 c2 d2 m X Z).2) * em) S := by
        funext S
        rw [hR1]
        change q m * ex X S * (scalarRoguePoly c1 d1 c2 d2 m X S).2 * em S =
          q m * ((ex X S * (scalarRoguePoly c1 d1 c2 d2 m X S).2) * em S)
        ring
      rw [hfn]
      refine hd.congr_deriv ?_
      simp only [Complex.star_def] at hexp_star_self hexp_star_ep
      have hI3 : I ^ 3 = -I := by
        calc
          I ^ 3 = I ^ 2 * I := by ring
          _ = -I := by rw [I_sq]; ring
      rw [laxV_def]
      have h1 :
          (starRingEnd ℂ) (unitPlaneWaveU X T) *
              (q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T))) =
            q m * (ex X T * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 *
              ((starRingEnd ℂ) (unitPlaneWaveU X T) * ep T))) := by ring
      split_ifs with hm1 hm2
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2) +
                      I * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 -
                        4 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2) -
                      I * (2 / 3) * (scalarRoguePoly c1 d1 c2 d2 (m - 2) X T).2)) * em T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * (-I / 2 * em T)) =
              3 / 2 * (2 / 3 * I) * (starRingEnd ℂ) (unitPlaneWaveU X T) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) +
                (3 / 2 * (2 / 3 * I) ^ 2 * I -
                  (I / 2) * ((starRingEnd ℂ) (unitPlaneWaveU X T) * unitPlaneWaveU X T)) *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                ((3 / 2) * (starRingEnd ℂ) (unitPlaneWaveU X T) *
                  (q (m - 1) * ex X T * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T) +
                  (3 * (2 / 3 * I)) * I *
                    (q (m - 1) * ex X T *
                      (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T)) +
                (3 / 2) * I *
                  (q (m - 2) * ex X T *
                    (scalarRoguePoly c1 d1 c2 d2 (m - 2) X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            laxVFirstOrder_eq, laxVSecondOrder_eq, matrixE_apply, matrixSigma3_apply,
            potentialQ_apply, hpx_unit, hR0, hR1, hR2] using hgoal
        rw [hexp_star_self, hq_step m hm1, hq_step2 m hm2]
        have h2 :
            (starRingEnd ℂ) (unitPlaneWaveU X T) *
                (q m * (2 * I / 3) *
                  (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T))) =
              q m * (2 * I / 3) *
                (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 *
                  ((starRingEnd ℂ) (unitPlaneWaveU X T) * ep T))) := by ring
        simp only [mul_assoc] at h1 h2 ⊢
        rw [h1, h2, hexp_star_ep]
        ring_nf
        rw [hI3]
        ring
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2) +
                      I * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 -
                        4 / 3 * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2))) * em T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * (-I / 2 * em T)) =
              3 / 2 * (2 / 3 * I) * (starRingEnd ℂ) (unitPlaneWaveU X T) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) +
                (3 / 2 * (2 / 3 * I) ^ 2 * I -
                  (I / 2) * ((starRingEnd ℂ) (unitPlaneWaveU X T) * unitPlaneWaveU X T)) *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) +
                ((3 / 2) * (starRingEnd ℂ) (unitPlaneWaveU X T) *
                  (q (m - 1) * ex X T * (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T) +
                  (3 * (2 / 3 * I)) * I *
                    (q (m - 1) * ex X T *
                      (scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).2 * em T)) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            laxVFirstOrder_eq, matrixE_apply, matrixSigma3_apply, potentialQ_apply, hpx_unit, hR0,
            hR1, hR2] using hgoal
        rw [hexp_star_self, hq_step m hm1]
        have h2 :
            (starRingEnd ℂ) (unitPlaneWaveU X T) *
                (q m * (2 * I / 3) *
                  (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 * ep T))) =
              q m * (2 * I / 3) *
                (ex X T * ((scalarRoguePoly c1 d1 c2 d2 (m - 1) X T).1 *
                  ((starRingEnd ℂ) (unitPlaneWaveU X T) * ep T))) := by ring
        simp only [mul_assoc] at h1 h2 ⊢
        rw [h1, h2, hexp_star_ep]
        ring_nf
        rw [hI3]
        ring
      · omega
      · suffices hgoal :
            q m *
                ((I * ex X T / 3 * (scalarRoguePoly c1 d1 c2 d2 m X T).2 +
                  ex X T *
                    (I * ((scalarRoguePoly c1 d1 c2 d2 m X T).1 -
                      (scalarRoguePoly c1 d1 c2 d2 m X T).2))) * em T +
                  ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * (-I / 2 * em T)) =
              3 / 2 * (2 / 3 * I) * (starRingEnd ℂ) (unitPlaneWaveU X T) *
                (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).1 * ep T) +
                (3 / 2 * (2 / 3 * I) ^ 2 * I -
                  (I / 2) * ((starRingEnd ℂ) (unitPlaneWaveU X T) * unitPlaneWaveU X T)) *
                  (q m * ex X T * (scalarRoguePoly c1 d1 c2 d2 m X T).2 * em T) by
          simpa [sub_eq_add_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            matrixE_apply, matrixSigma3_apply, potentialQ_apply, hpx_unit, hR0, hR1, hR2] using
            hgoal
        rw [hexp_star_self]
        simp only [mul_assoc] at h1 ⊢
        rw [h1, hexp_star_ep]
        ring_nf
        rw [hI3]
        ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue]
      have hfn :
          (fun S ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m X S 2) = fun _ ↦ 0 := by
        funext S; exact hR2 m X S
      rw [hfn]
      convert hasDerivAt_const T (0 : ℂ) using 1
      split_ifs <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two, Matrix.mul_apply,
        laxV_def, laxVFirstOrder_eq, laxVSecondOrder_eq, matrixE_apply, matrixSigma3_apply,
        potentialQ_apply, hpx_unit, hpx_zero, hR2]

end Papers.arxiv_1605_06132
