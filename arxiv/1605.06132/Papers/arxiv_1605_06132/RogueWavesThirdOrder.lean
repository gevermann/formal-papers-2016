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

public import Papers.arxiv_1605_06132.RogueWaves

/-!
# Second-Order PDE Verification, Third-Order Rogue Waves, and Proportionality

Proves the polarization-scaling invariance of the `3`-jet Manakov Lax equations at
`λ₁ = (2/3) i √(a² + b²)`, proves smoothness and non-degeneracy of the `3`-step generalized Darboux
hierarchy, establishes that the second-order `(rogueWaveU2, rogueWaveV2)` and third-order
`(rogueWaveU3, rogueWaveV3)` vector rogue waves are exact global solutions to the focusing Manakov
system, proves the origin crest amplification factor `7` at `c₁ = d₁ = c₂ = d₂ = 0`, and verifies
component proportionality `b u[k] = a v[k]` for `k = 1, 2, 3`.

## Main declarations

- `Papers.arxiv_1605_06132.isManakovSolution_rogueWave2`
- `Papers.arxiv_1605_06132.rogueWaveU3`, `Papers.arxiv_1605_06132.rogueWaveV3`,
  `Papers.arxiv_1605_06132.isManakovSolution_rogueWave3`
- `Papers.arxiv_1605_06132.norm_rogueWave3_origin`
- `Papers.arxiv_1605_06132.rogueWave1_proportional`,
  `Papers.arxiv_1605_06132.rogueWave2_proportional`,
  `Papers.arxiv_1605_06132.rogueWave3_proportional`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (21)–(28)), Section 3 (Equation (32) and
  prose construction for orders 2 and 3), Section 4, and Section 6 (Appendix).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

private lemma laxVFirstOrder_eq (u v : ℝ → ℝ → ℂ) (lam1 : ℂ) (x t : ℝ) :
    laxVFirstOrder u v lam1 x t =
      (3 * lam1) • matrixE + (3 / 2 : ℂ) • potentialQ (u x t) (v x t) := rfl

private lemma laxVSecondOrder_eq :
    laxVSecondOrder = (3 / 2 : ℂ) • matrixE := rfl

private lemma polarizeJet_eq (a b : ℝ) (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (m : ℕ) (x t : ℝ) :
    polarizeJet a b φ m x t =
      let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let beta : ℝ := a ^ 2 + b ^ 2
      polarizeVec a b (((s : ℂ)⁻¹ ^ m) • φ m (s * x) (beta * t)) := rfl

private lemma polarizeVec_eq (a b : ℝ) (v : ℂ × ℂ) :
    polarizeVec a b v =
      let s : ℂ := (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
      ![v.1, ((a : ℂ) / s) * v.2, ((b : ℂ) / s) * v.2] := rfl

private lemma planeWaveU_eq (a b x t : ℝ) :
    planeWaveU a b x t =
      (a : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

private lemma planeWaveV_eq (a b x t : ℝ) :
    planeWaveV a b x t =
      (b : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

private lemma unitPlaneWaveU_eq (X T : ℝ) :
    unitPlaneWaveU X T = Complex.exp (I * (T : ℂ)) := rfl

private lemma iteratedGeneralizedDarboux_succ_eq (u0 v0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) (k : ℕ) :
    iteratedGeneralizedDarboux u0 v0 lam1 R_jet (k + 1) =
      let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet k
      (darbouxFieldU st.1 lam1 (st.2.2 0), darbouxFieldV st.2.1 lam1 (st.2.2 0),
        darbouxStepJet lam1 st.2.2) := rfl

private lemma scalarRogueJet3_zero_eq (c1 d1 c2 d2 : ℝ) (X T : ℝ) :
    scalarRogueJet3 c1 d1 c2 d2 0 X T = scalarRogueJet c1 d1 c2 d2 0 X T := rfl

private lemma scalarRogueJet3_succ_eq (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) :
    scalarRogueJet3 c1 d1 c2 d2 (m + 1) X T =
      scalarRogueJet c1 d1 c2 d2 (m + 1) X T + scalarRogueJet c1 d1 c2 d2 m X T := rfl

private lemma scalarRogueJet_eq (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) :
    scalarRogueJet c1 d1 c2 d2 m X T =
      let scale : ℂ := ((3 / (2 * I)) ^ m) * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
      let p := scalarRoguePoly c1 d1 c2 d2 m X T
      (scale * p.1 * Complex.exp (I * (T : ℂ) / 2),
       scale * p.2 * Complex.exp (-I * (T : ℂ) / 2)) := rfl

private lemma scalarRoguePoly_eq (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) :
    scalarRoguePoly c1 d1 c2 d2 m X T =
      let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
      let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
      let W2 : ℂ := (c2 : ℂ) + I * (d2 : ℂ)
      let e1 : ℂ := ((X : ℂ) + 2 * I * (T : ℂ)) / 3
      let e2 : ℂ := I * (T : ℂ) / 3
      let mu1 : ℂ := 2 * W0 ^ 2
      let mu2 : ℂ := W0 ^ 2 + 4 * W0 * W1
      let C0 : ℂ := 1; let C1 : ℂ := mu1 / 2; let C2 : ℂ := mu2 / 2 + mu1 ^ 2 / 24
      let B0 : ℂ := 2 * W0; let B1 : ℂ := W0 + 2 * W1; let B2 : ℂ := W1 + 2 * W2
      let S0 : ℂ := 1; let S1 : ℂ := mu1 / 6; let S2 : ℂ := mu2 / 6 + mu1 ^ 2 / 120
      let D0 : ℂ := B0 * S0; let D1 : ℂ := B0 * S1 + B1 * S0
      let D2 : ℂ := B0 * S2 + B1 * S1 + B2 * S0
      let E0 : ℂ := 1; let E1 : ℂ := e1; let E2 : ℂ := e2 + e1 ^ 2 / 2
      match m with
      | 0 => (E0 * (C0 + D0), E0 * (-C0 + D0))
      | 1 => (E0 * (C1 + D1) + E1 * (C0 + D0), E0 * (-C1 + D1) + E1 * (-C0 + D0))
      | _ => (E0 * (C2 + D2) + E1 * (C1 + D1) + E2 * (C0 + D0),
              E0 * (-C2 + D2) + E1 * (-C1 + D1) + E2 * (-C0 + D0)) := rfl

private lemma scalarRogueWave1_eq (X T : ℝ) :
    scalarRogueWave1 X T =
      Complex.exp (I * (T : ℂ)) *
        (-1 + 4 * (1 + 2 * I * (T : ℂ)) / ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)) := rfl

private lemma scalarRogueWave2_eq (c1 d1 X T : ℝ) :
    scalarRogueWave2 c1 d1 X T =
      let q := scalarSecondJetPoly c1 d1 X T
      let denom : ℂ := ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ)
      scalarRogueWave1 X T - 4 * Complex.exp (I * (T : ℂ)) * q.1 * star q.2 / denom := rfl

private lemma scalarSecondJetPoly_eq (c1 d1 X T : ℝ) :
    scalarSecondJetPoly c1 d1 X T =
      let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
      let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
      let wbar : ℂ := 2 * (X : ℂ) - 2 * I * (T : ℂ)
      let D : ℂ := ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)
      let Z : ℂ := (8 / 3 : ℂ) * W0 ^ 3 - 2 * W0 - 4 * W1
      (D * (2 * W0 + 1) + (wbar - 1) * Z, D * (2 * W0 - 1) - (wbar + 1) * Z) := rfl

private lemma polarizeFieldU_eq (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    polarizeFieldU a b U x t =
      (a : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t) := rfl

private lemma polarizeFieldV_eq (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    polarizeFieldV a b U x t =
      (b : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t) := rfl

private lemma scalarRoguePoly_one_eq (c1 d1 c2 d2 X T : ℝ) :
    scalarRoguePoly c1 d1 c2 d2 1 X T =
      let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
      let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
      ((2 / 3 : ℂ) * W0 ^ 3 + (5 / 3 : ℂ) * W0 ^ 2 + (4 / 3 : ℂ) * W0 +
        2 * W1 + (2 / 3 : ℂ) * (I * (T : ℂ)) * W0 + (1 / 3 : ℂ) * (I * (T : ℂ)),
       (2 / 3 : ℂ) * W0 ^ 3 - (1 / 3 : ℂ) * W0 ^ 2 + (2 / 3 : ℂ) * W0 +
        2 * W1 + (2 / 3 : ℂ) * (I * (T : ℂ)) * W0 - (1 / 3 : ℂ) * (I * (T : ℂ))) := by
  rw [scalarRoguePoly_eq]; simp only; ext <;> ring

private lemma scalarRoguePoly_two_eq (c1 d1 c2 d2 X T : ℝ) :
    scalarRoguePoly c1 d1 c2 d2 2 X T =
      let IT : ℂ := I * (T : ℂ)
      let W0 : ℂ := (X : ℂ) + IT
      let W1 : ℂ := IT + (c1 : ℂ) + I * (d1 : ℂ)
      let W2 : ℂ := (c2 : ℂ) + I * (d2 : ℂ)
      ((1 / 15 : ℂ) * W0 ^ 5 + (7 / 18 : ℂ) * W0 ^ 4 + (10 / 9 : ℂ) * W0 ^ 3 +
        ((8 / 9 : ℂ) + 2 * W1) * W0 ^ 2 + ((8 / 3 : ℂ) * W1) * W0 + W1 + 2 * W2 +
        (2 / 9 : ℂ) * IT * W0 ^ 3 + (5 / 9 : ℂ) * IT * W0 ^ 2 + (10 / 9 : ℂ) * IT * W0 +
        (2 / 3 : ℂ) * IT * W1 + (1 / 3 : ℂ) * IT + (1 / 9 : ℂ) * IT ^ 2 * W0 +
        (1 / 18 : ℂ) * IT ^ 2,
       (1 / 15 : ℂ) * W0 ^ 5 + (1 / 18 : ℂ) * W0 ^ 4 + (4 / 9 : ℂ) * W0 ^ 3 +
        (-(2 / 9 : ℂ) + 2 * W1) * W0 ^ 2 - ((4 / 3 : ℂ) * W1) * W0 + W1 + 2 * W2 +
        (2 / 9 : ℂ) * IT * W0 ^ 3 - (1 / 9 : ℂ) * IT * W0 ^ 2 + (8 / 9 : ℂ) * IT * W0 +
        (2 / 3 : ℂ) * IT * W1 - (1 / 3 : ℂ) * IT + (1 / 9 : ℂ) * IT ^ 2 * W0 -
        (1 / 18 : ℂ) * IT ^ 2) := by
  rw [scalarRoguePoly_eq]; simp only; ext <;> ring

private lemma scalarIteratedDarboux_zero_eq (U0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ) :
    scalarIteratedDarboux U0 lam1 φ_jet 0 = (U0, φ_jet) := rfl

private lemma scalarIteratedDarboux_succ_eq (U0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) :
    scalarIteratedDarboux U0 lam1 φ_jet (k + 1) =
      (scalarDarbouxField (scalarIteratedDarboux U0 lam1 φ_jet k).1 lam1
        ((scalarIteratedDarboux U0 lam1 φ_jet k).2 0),
       scalarDarbouxStepJet lam1 (scalarIteratedDarboux U0 lam1 φ_jet k).2) := rfl

private lemma scalarDarbouxField_eq (U : ℝ → ℝ → ℂ) (lam1 : ℂ) (φ0 : ℝ → ℝ → ℂ × ℂ) (X T : ℝ) :
    scalarDarbouxField U lam1 φ0 X T =
      U X T +
        3 * I * (lam1 - star lam1) * (φ0 X T).1 * star (φ0 X T).2 /
          ((‖(φ0 X T).1‖ ^ 2 + ‖(φ0 X T).2‖ ^ 2 : ℝ) : ℂ) := rfl

private lemma scalarDarbouxAtBase_eq (φ : ℂ × ℂ) (lam1 : ℂ) (ψ : ℂ × ℂ) :
    scalarDarbouxAtBase φ lam1 ψ =
      let denom : ℂ := ((‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 : ℝ) : ℂ)
      let c : ℂ := (lam1 - star lam1) / denom
      (c * (‖φ.2‖ ^ 2 : ℂ) * ψ.1 - c * φ.1 * star φ.2 * ψ.2,
       -c * φ.2 * star φ.1 * ψ.1 + c * (‖φ.1‖ ^ 2 : ℂ) * ψ.2) := rfl

private lemma scalarDarbouxStepJet_eq (lam1 : ℂ) (φ_jet : ℕ → ℝ → ℝ → ℂ × ℂ) (m : ℕ) (X T : ℝ) :
    scalarDarbouxStepJet lam1 φ_jet m X T =
      φ_jet m X T + scalarDarbouxAtBase (φ_jet 0 X T) lam1 (φ_jet (m + 1) X T) := rfl

/-! ### Polarization Scaling of the `3`-Jet Manakov Lax Equations -/

private lemma polarizeJet_scale_eq (a b : ℝ) (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) (y r : ℝ) :
    polarizeJet a b φ k y r =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ k) •
        polarizeVec a b
          (polarizeJet 1 0 φ k (Real.sqrt (a ^ 2 + b ^ 2) * y) ((a ^ 2 + b ^ 2) * r) 0,
           polarizeJet 1 0 φ k (Real.sqrt (a ^ 2 + b ^ 2) * y) ((a ^ 2 + b ^ 2) * r) 1) := by
  ext i; fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq] <;> ring

private lemma polarizeJet_unit_two_eq (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) (y r : ℝ) :
    polarizeJet 1 0 φ k y r 2 = 0 := by
  simp [polarizeJet_eq, polarizeVec_eq]

private lemma inv_pow_sub_one {z : ℂ} (hz : z ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    z⁻¹ ^ (k - 1) = z * (z⁻¹ ^ k) := by
  cases k with
  | zero => omega
  | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp [hz]

private lemma inv_pow_sub_two {z : ℂ} (hz : z ≠ 0) (k : ℕ) (hk : 2 ≤ k) :
    z⁻¹ ^ (k - 2) = z ^ 2 * (z⁻¹ ^ k) := by
  have h1 := inv_pow_sub_one hz k (by omega)
  have h2 := inv_pow_sub_one hz (k - 1) (by omega)
  rw [show k - 1 - 1 = k - 2 by omega] at h2
  rw [h2, h1]; ring

private lemma sqrt_sum_sq_ne_zero {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) :
    (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ≠ 0 := by
  refine Complex.ofReal_ne_zero.mpr fun h ↦ hbeta ?_
  have h0 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = 0 := by rw [h]; ring
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  linarith

private lemma complex_sqrt_sum_sq (a b : ℝ) :
    (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
  exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)

private lemma partialX_const_in_x (f : ℝ → ℝ → ℂ) (x t : ℝ) (h : ∀ y, f y t = f x t) :
    partialX f x t = 0 := by
  rw [partialX_def]
  have hf : (fun y ↦ f y t) = fun _ ↦ f x t := funext h
  rw [hf]
  exact (hasDerivAt_const x (f x t)).deriv

private lemma partialX_unitPlaneWaveU_eq_zero (y r : ℝ) :
    partialX unitPlaneWaveU y r = 0 :=
  partialX_const_in_x unitPlaneWaveU y r fun _ ↦ rfl

private lemma partialX_zero_eq_zero (y r : ℝ) :
    partialX (0 : ℝ → ℝ → ℂ) y r = 0 :=
  partialX_const_in_x 0 y r fun _ ↦ rfl

private lemma partialX_planeWaveU_eq_zero (a b y r : ℝ) :
    partialX (planeWaveU a b) y r = 0 :=
  partialX_const_in_x (planeWaveU a b) y r fun _ ↦ rfl

private lemma partialX_planeWaveV_eq_zero (a b y r : ℝ) :
    partialX (planeWaveV a b) y r = 0 :=
  partialX_const_in_x (planeWaveV a b) y r fun _ ↦ rfl

private lemma exp_planeWave_eq_unit (a b x t : ℝ) :
    Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ)) =
      unitPlaneWaveU (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t) := by
  rw [unitPlaneWaveU_eq]
  congr 1
  push_cast
  ring

private lemma unitPlaneWaveU_mul_star (x t : ℝ) :
    unitPlaneWaveU x t * star (unitPlaneWaveU x t) = 1 := by
  rw [unitPlaneWaveU_eq, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : I * (t : ℂ) + (starRingEnd ℂ) (I * (t : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [h0, Complex.exp_zero]

private lemma laxU_planeWave_apply (a b : ℝ) (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxU (planeWaveU a b) (planeWaveV a b) lam x t i j =
      let e := unitPlaneWaveU (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)
      if i = 0 then
        if j = 0 then lam * (-2 * I) else if j = 1 then -(a : ℂ) * e else -(b : ℂ) * e
      else if j = 0 then
        if i = 1 then (a : ℂ) * star e else (b : ℂ) * star e
      else if i = j then lam * I else 0 := by
  rw [laxU_def, planeWaveU_eq, planeWaveV_eq, exp_planeWave_eq_unit a b x t]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul, Complex.conj_ofReal] <;>
    ring

private lemma potentialQ_sq_apply (u v : ℂ) (i j : Fin 3) :
    (potentialQ u v ^ 2) i j =
      if i = 0 then
        if j = 0 then -(u * star u + v * star v) else 0
      else if i = 1 then
        if j = 1 then -(star u * u) else if j = 2 then -(star u * v) else 0
      else
        if j = 1 then -(star v * u) else if j = 2 then -(star v * v) else 0 := by
  (fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three]); ring

private lemma potentialQ_planeWave_sq (a b : ℝ) (e : ℂ) (he : e * star e = 1) (i j : Fin 3) :
    (potentialQ ((a : ℂ) * e) ((b : ℂ) * e) ^ 2) i j =
      if i = 0 then
        if j = 0 then -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) else 0
      else if i = 1 then
        if j = 1 then -((a : ℂ) ^ 2) else if j = 2 then -((a : ℂ) * (b : ℂ)) else 0
      else
        if j = 1 then -((b : ℂ) * (a : ℂ)) else if j = 2 then -((b : ℂ) ^ 2) else 0 := by
  have he' : star e * e = 1 := by rw [mul_comm, he]
  rw [potentialQ_sq_apply]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  split_ifs
  · calc -((a : ℂ) * e * ((starRingEnd ℂ) e * (a : ℂ)) +
        (b : ℂ) * e * ((starRingEnd ℂ) e * (b : ℂ)))
      = -((a : ℂ) ^ 2 * (e * (starRingEnd ℂ) e) +
          (b : ℂ) ^ 2 * (e * (starRingEnd ℂ) e)) := by ring
      _ = -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
          have h1 : e * (starRingEnd ℂ) e = 1 := he
          rw [h1]; ring
  · rfl
  · calc -((starRingEnd ℂ) e * (a : ℂ) * ((a : ℂ) * e))
      = -((a : ℂ) ^ 2 * ((starRingEnd ℂ) e * e)) := by ring
      _ = -((a : ℂ) ^ 2) := by
          have h2 : (starRingEnd ℂ) e * e = 1 := he'
          rw [h2]; ring
  · calc -((starRingEnd ℂ) e * (a : ℂ) * ((b : ℂ) * e))
      = -((a : ℂ) * (b : ℂ) * ((starRingEnd ℂ) e * e)) := by ring
      _ = -((a : ℂ) * (b : ℂ)) := by
          have h2 : (starRingEnd ℂ) e * e = 1 := he'
          rw [h2]; ring
  · rfl
  · calc -((starRingEnd ℂ) e * (b : ℂ) * ((a : ℂ) * e))
      = -((b : ℂ) * (a : ℂ) * ((starRingEnd ℂ) e * e)) := by ring
      _ = -((b : ℂ) * (a : ℂ)) := by
          have h2 : (starRingEnd ℂ) e * e = 1 := he'
          rw [h2]; ring
  · calc -((starRingEnd ℂ) e * (b : ℂ) * ((b : ℂ) * e))
      = -((b : ℂ) ^ 2 * ((starRingEnd ℂ) e * e)) := by ring
      _ = -((b : ℂ) ^ 2) := by
          have h2 : (starRingEnd ℂ) e * e = 1 := he'
          rw [h2]; ring
  · rfl

private lemma laxV_planeWave_apply (a b : ℝ) (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxV (planeWaveU a b) (planeWaveV a b) lam x t i j =
      let e := unitPlaneWaveU (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)
      let beta : ℂ := ((a ^ 2 + b ^ 2 : ℝ) : ℂ)
      if i = 0 then
        if j = 0 then (3 / 2 : ℂ) * lam ^ 2 * (-2 * I) + (I / 2 : ℂ) * beta
        else if j = 1 then -((3 / 2 : ℂ) * lam * (a : ℂ) * e)
        else -((3 / 2 : ℂ) * lam * (b : ℂ) * e)
      else if i = 1 then
        if j = 0 then (3 / 2 : ℂ) * lam * (a : ℂ) * star e
        else if j = 1 then (3 / 2 : ℂ) * lam ^ 2 * I - (I / 2 : ℂ) * (a : ℂ) ^ 2
        else -((I / 2 : ℂ) * (a : ℂ) * (b : ℂ))
      else
        if j = 0 then (3 / 2 : ℂ) * lam * (b : ℂ) * star e
        else if j = 1 then -((I / 2 : ℂ) * (a : ℂ) * (b : ℂ))
        else (3 / 2 : ℂ) * lam ^ 2 * I - (I / 2 : ℂ) * (b : ℂ) ^ 2 := by
  have hsq := potentialQ_planeWave_sq a b
    (unitPlaneWaveU (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t))
    (unitPlaneWaveU_mul_star _ _)
  rw [laxV_def, partialX_planeWaveU_eq_zero, partialX_planeWaveV_eq_zero,
    planeWaveU_eq, planeWaveV_eq, exp_planeWave_eq_unit a b x t]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, hsq, star_mul, Complex.conj_ofReal] <;>
    ring

private lemma laxU_unit_apply (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxU unitPlaneWaveU 0 lam x t i j =
      let e := unitPlaneWaveU x t
      if i = 0 then
        if j = 0 then lam * (-2 * I) else if j = 1 then -e else 0
      else if j = 0 then
        if i = 1 then star e else 0
      else if i = j then lam * I else 0 := by
  rw [laxU_def]
  fin_cases i <;> fin_cases j <;> simp

private lemma laxV_unit_apply (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxV unitPlaneWaveU 0 lam x t i j =
      if i = 0 then
        if j = 0 then (3 / 2 : ℂ) * lam ^ 2 * (-2 * I) + (I / 2 : ℂ)
        else if j = 1 then -((3 / 2 : ℂ) * lam * unitPlaneWaveU x t) else 0
      else if i = 1 then
        if j = 0 then (3 / 2 : ℂ) * lam * star (unitPlaneWaveU x t)
        else if j = 1 then (3 / 2 : ℂ) * lam ^ 2 * I - (I / 2 : ℂ) else 0
      else
        if j = 2 then (3 / 2 : ℂ) * lam ^ 2 * I else 0 := by
  have hsq : ∀ a' b' : Fin 3,
      (potentialQ (unitPlaneWaveU x t) 0 ^ 2) a' b' =
        if a' = 0 then if b' = 0 then -1 else 0
        else if a' = 1 then if b' = 1 then -1 else 0 else 0 := by
    intro a' b'
    simpa using potentialQ_planeWave_sq 1 0 (unitPlaneWaveU x t) (unitPlaneWaveU_mul_star x t) a' b'
  rw [laxV_def, partialX_unitPlaneWaveU_eq_zero, partialX_zero_eq_zero]
  (fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, hsq]); ring

private lemma laxVFirstOrder_planeWave_apply (a b : ℝ) (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxVFirstOrder (planeWaveU a b) (planeWaveV a b) lam x t i j =
      let e := unitPlaneWaveU (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)
      if i = 0 then
        if j = 0 then 3 * lam * (-2 * I)
        else if j = 1 then -((3 / 2 : ℂ) * (a : ℂ) * e)
        else -((3 / 2 : ℂ) * (b : ℂ) * e)
      else if j = 0 then
        if i = 1 then (3 / 2 : ℂ) * (a : ℂ) * star e
        else (3 / 2 : ℂ) * (b : ℂ) * star e
      else if i = j then 3 * lam * I else 0 := by
  rw [laxVFirstOrder_eq, planeWaveU_eq, planeWaveV_eq, exp_planeWave_eq_unit a b x t]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul, Complex.conj_ofReal] <;> ring

private lemma laxVFirstOrder_unit_apply (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    laxVFirstOrder unitPlaneWaveU 0 lam x t i j =
      if i = 0 then
        if j = 0 then 3 * lam * (-2 * I)
        else if j = 1 then -((3 / 2 : ℂ) * unitPlaneWaveU x t) else 0
      else if j = 0 then
        if i = 1 then (3 / 2 : ℂ) * star (unitPlaneWaveU x t) else 0
      else if i = j then 3 * lam * I else 0 := by
  rw [laxVFirstOrder_eq]
  fin_cases i <;> fin_cases j <;> simp

private lemma polarizeVec_mulVec_linear {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c00 c11 d01 d10 scale : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (v : ℂ × ℂ)
    (hA00 : A 0 0 = scale * c00)
    (hA01 : A 0 1 = (a : ℂ) * d01) (hA02 : A 0 2 = (b : ℂ) * d01)
    (hA10 : A 1 0 = (a : ℂ) * d10) (hA11 : A 1 1 = scale * c11) (hA12 : A 1 2 = 0)
    (hA20 : A 2 0 = (b : ℂ) * d10) (hA21 : A 2 1 = 0) (hA22 : A 2 2 = scale * c11)
    (hB00 : B 0 0 = c00) (hB01 : B 0 1 = d01) (hB02 : B 0 2 = 0)
    (hB10 : B 1 0 = d10) (hB11 : B 1 1 = c11) (hB12 : B 1 2 = 0) :
    let w := B *ᵥ ![v.1, v.2, 0]
    (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = scale →
    A *ᵥ polarizeVec a b v = scale • polarizeVec a b (w 0, w 1) := by
  intro w hs_eq
  have hs_ne : scale ≠ 0 := by rw [← hs_eq]; exact sqrt_sum_sq_ne_zero hbeta
  have hsq : scale ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    rw [← hs_eq]; exact complex_sqrt_sum_sq a b
  ext i
  fin_cases i
  · change (A *ᵥ polarizeVec a b v) 0 = (scale • polarizeVec a b (w 0, w 1)) 0
    dsimp only [w]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      polarizeVec_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    rw [hA00, hA01, hA02, hB00, hB01, hB02, hs_eq]
    field_simp [hs_ne]; ring_nf; rw [hsq]; ring
  · change (A *ᵥ polarizeVec a b v) 1 = (scale • polarizeVec a b (w 0, w 1)) 1
    dsimp only [w]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      polarizeVec_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    rw [hA10, hA11, hA12, hB10, hB11, hB12, hs_eq]
    field_simp [hs_ne]; ring
  · change (A *ᵥ polarizeVec a b v) 2 = (scale • polarizeVec a b (w 0, w 1)) 2
    dsimp only [w]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      polarizeVec_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    rw [hA20, hA21, hA22, hB10, hB11, hB12, hs_eq]
    field_simp [hs_ne]; ring

private lemma polarizeVec_mulVec_laxU {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) (lam : ℂ)
    (x t : ℝ) (v : ℂ × ℂ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let beta : ℝ := a ^ 2 + b ^ 2
    let w := laxU unitPlaneWaveU 0 lam (s * x) (beta * t) *ᵥ ![v.1, v.2, 0]
    laxU (planeWaveU a b) (planeWaveV a b) ((s : ℂ) * lam) x t *ᵥ polarizeVec a b v =
      (s : ℂ) • polarizeVec a b (w 0, w 1) := by
  intro s beta w
  refine polarizeVec_mulVec_linear hbeta (lam * (-2 * I)) (lam * I)
    (-unitPlaneWaveU (s * x) (beta * t)) (star (unitPlaneWaveU (s * x) (beta * t)))
    (s : ℂ) (laxU (planeWaveU a b) (planeWaveV a b) ((s : ℂ) * lam) x t)
    (laxU unitPlaneWaveU 0 lam (s * x) (beta * t)) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ rfl
  all_goals
    first
    | (rw [laxU_planeWave_apply]; dsimp only [s, beta]
       simp only [Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte]; ring)
    | (rw [laxU_planeWave_apply]; dsimp only [s, beta]; simp)
    | (rw [laxU_unit_apply]; dsimp only [s, beta]; simp)

private lemma polarizeVec_mulVec_matrixE (a b : ℝ) (v : ℂ × ℂ) :
    matrixE *ᵥ polarizeVec a b v =
      polarizeVec a b ((matrixE *ᵥ ![v.1, v.2, 0]) 0, (matrixE *ᵥ ![v.1, v.2, 0]) 1) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, polarizeVec_eq] <;> ring

private lemma polarizeVec_mulVec_laxV {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) (lam : ℂ)
    (x t : ℝ) (v : ℂ × ℂ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let beta : ℝ := a ^ 2 + b ^ 2
    let w := laxV unitPlaneWaveU 0 lam (s * x) (beta * t) *ᵥ ![v.1, v.2, 0]
    laxV (planeWaveU a b) (planeWaveV a b) ((s : ℂ) * lam) x t *ᵥ polarizeVec a b v =
      (beta : ℂ) • polarizeVec a b (w 0, w 1) := by
  intro s beta w
  have hs_ne : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ≠ 0 := sqrt_sum_sq_ne_zero hbeta
  have hsqrt_sq : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 :=
    complex_sqrt_sum_sq a b
  ext i
  fin_cases i <;>
    simp [laxV_planeWave_apply, laxV_unit_apply, polarizeVec_eq, w, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, s, beta] <;>
    field_simp [hs_ne] <;>
    ring_nf <;>
    rw [hsqrt_sq] <;>
    ring

private lemma polarizeVec_mulVec_laxVFirstOrder {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) (lam : ℂ)
    (x t : ℝ) (v : ℂ × ℂ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let beta : ℝ := a ^ 2 + b ^ 2
    let w := laxVFirstOrder unitPlaneWaveU 0 lam (s * x) (beta * t) *ᵥ ![v.1, v.2, 0]
    laxVFirstOrder (planeWaveU a b) (planeWaveV a b) ((s : ℂ) * lam) x t *ᵥ polarizeVec a b v =
      (s : ℂ) • polarizeVec a b (w 0, w 1) := by
  intro s beta w
  refine polarizeVec_mulVec_linear hbeta (3 * lam * (-2 * I)) (3 * lam * I)
    (-((3 / 2 : ℂ) * unitPlaneWaveU (s * x) (beta * t)))
    ((3 / 2 : ℂ) * star (unitPlaneWaveU (s * x) (beta * t)))
    (s : ℂ) (laxVFirstOrder (planeWaveU a b) (planeWaveV a b) ((s : ℂ) * lam) x t)
    (laxVFirstOrder unitPlaneWaveU 0 lam (s * x) (beta * t)) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ rfl
  all_goals
    first
    | (rw [laxVFirstOrder_planeWave_apply]; dsimp only [s, beta]
       simp only [Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte]; ring)
    | (rw [laxVFirstOrder_planeWave_apply]; dsimp only [s, beta]; simp)
    | (rw [laxVFirstOrder_unit_apply]; dsimp only [s, beta]; simp)

private lemma polarizeVec_mulVec_laxVSecondOrder (a b : ℝ) (v : ℂ × ℂ) :
    laxVSecondOrder *ᵥ polarizeVec a b v =
      polarizeVec a b ((laxVSecondOrder *ᵥ ![v.1, v.2, 0]) 0,
        (laxVSecondOrder *ᵥ ![v.1, v.2, 0]) 1) := by
  ext i
  fin_cases i <;>
    simp [laxVSecondOrder_eq, Matrix.mulVec, dotProduct, polarizeVec_eq] <;> ring

private lemma polarizeJet_as_unit_vec (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) (y r : ℝ) :
    ![polarizeJet 1 0 φ k y r 0, polarizeJet 1 0 φ k y r 1, 0] =
      polarizeJet 1 0 φ k y r := by
  ext i
  fin_cases i <;> simp [polarizeJet_unit_two_eq]

private lemma polarizeVec_unit_pair (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) (y r : ℝ) :
    polarizeJet 1 0 φ k y r 0 = (φ k y r).1 ∧
    polarizeJet 1 0 φ k y r 1 = (φ k y r).2 := by
  simp [polarizeJet_eq, polarizeVec_eq]

private noncomputable def polarizeCoeff (a b : ℝ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => (a : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
  | 2 => (b : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)

private def polarizeIndex : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1

private lemma polarizeJet_apply_scale (a b : ℝ) (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (k : ℕ) (y r : ℝ)
    (i : Fin 3) :
    polarizeJet a b φ k y r i =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ k) * polarizeCoeff a b i *
        polarizeJet 1 0 φ k (Real.sqrt (a ^ 2 + b ^ 2) * y) ((a ^ 2 + b ^ 2) * r)
          (polarizeIndex i) := by
  fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq, polarizeCoeff, polarizeIndex] <;> ring

private lemma polarizeVec_smul_apply (a b : ℝ) (c : ℂ) (w : Fin 3 → ℂ) (i : Fin 3) :
    (c • polarizeVec a b (w 0, w 1)) i = c * polarizeCoeff a b i * w (polarizeIndex i) := by
  fin_cases i <;> simp [polarizeVec_eq, polarizeCoeff, polarizeIndex] <;> ring

private lemma polarizeJet_mulVec_comm {a b : ℝ} (φ : ℕ → ℝ → ℝ → ℂ × ℂ)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (k : ℕ) (x t : ℝ)
    (hAB : A *ᵥ polarizeVec a b (φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)) =
      c • polarizeVec a b
        ((B *ᵥ ![(φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)).1,
          (φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)).2, 0]) 0,
         (B *ᵥ ![(φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)).1,
          (φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)).2, 0]) 1))
    (i : Fin 3) :
    (A *ᵥ polarizeJet a b φ k x t) i =
      ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ k * c) * polarizeCoeff a b i *
        (B *ᵥ polarizeJet 1 0 φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t))
          (polarizeIndex i) := by
  have hpair := polarizeVec_unit_pair φ k (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t)
  rw [← hpair.1, ← hpair.2, polarizeJet_as_unit_vec] at hAB
  rw [polarizeJet_scale_eq a b φ k x t, Matrix.mulVec_smul, hpair.1, hpair.2, hAB, smul_smul,
    polarizeVec_smul_apply]

private lemma polarizeJet_laxU {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) (x t : ℝ) (m : ℕ) (hm : m < 3) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    ∀ i : Fin 3,
      HasDerivAt (fun y ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m y t i)
        ((laxU (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
          polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t +
          (if 1 ≤ m then
            matrixE *ᵥ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 1) x t
          else 0)) i) x := by
  intro s lam1 i
  let beta : ℝ := a ^ 2 + b ^ 2
  have hs_ne : (s : ℂ) ≠ 0 := sqrt_sum_sq_ne_zero hbeta
  have hjet := isManakovLaxJetAt_scalarRogueJet3 c1 d1 c2 d2 (s * x) (beta * t)
  rw [isManakovLaxJetAt_iff] at hjet
  rcases hjet m hm with ⟨hx, _⟩
  have hlinX : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
    simpa using (hasDerivAt_id x).const_mul s
  have hfn : (fun y ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m y t i) =
      fun y ↦ ((s : ℂ)⁻¹ ^ m) * polarizeCoeff a b i *
        polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) m (s * y) (beta * t) (polarizeIndex i) :=
    funext fun y ↦ polarizeJet_apply_scale a b _ m y t i
  rw [hfn]
  refine (((hx (polarizeIndex i)).scomp x hlinX).const_mul
    (((s : ℂ)⁻¹ ^ m) * polarizeCoeff a b i)).congr_deriv ?_
  have hcommU := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2)
    (laxU (planeWaveU a b) (planeWaveV a b) lam1 x t)
    (laxU unitPlaneWaveU 0 ((2 / 3 : ℂ) * I) (s * x) (beta * t)) (s : ℂ) m x t
    (polarizeVec_mulVec_laxU hbeta ((2 / 3 : ℂ) * I) x t _) i
  rw [Pi.add_apply]
  change _ = (laxU (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
      polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t) i +
    (if 1 ≤ m then
      matrixE *ᵥ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 1) x t
    else 0) i
  rw [hcommU]
  split_ifs with hm1
  · have hcommE := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2) matrixE matrixE 1
      (m - 1) x t (by simpa using polarizeVec_mulVec_matrixE a b _) i
    rw [hcommE, inv_pow_sub_one hs_ne m hm1]
    dsimp only [s, beta]
    simp only [real_smul]
    ring
  · dsimp only [s, beta]
    simp only [Pi.zero_apply, real_smul]
    ring

private lemma polarizeJet_laxV {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) (x t : ℝ) (m : ℕ) (hm : m < 3) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    ∀ i : Fin 3,
      HasDerivAt (fun r ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x r i)
        ((laxV (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
          polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t +
          (if 1 ≤ m then
            laxVFirstOrder (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
              polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 1) x t
          else 0) +
          (if 2 ≤ m then
            laxVSecondOrder *ᵥ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 2) x t
          else 0)) i) t := by
  intro s lam1 i
  let beta : ℝ := a ^ 2 + b ^ 2
  have hs_ne : (s : ℂ) ≠ 0 := sqrt_sum_sq_ne_zero hbeta
  have hs_sq : (beta : ℂ) = (s : ℂ) ^ 2 := by
    have h1 := (complex_sqrt_sum_sq a b).symm
    push_cast [beta]
    exact h1
  have hjet := isManakovLaxJetAt_scalarRogueJet3 c1 d1 c2 d2 (s * x) (beta * t)
  rw [isManakovLaxJetAt_iff] at hjet
  rcases hjet m hm with ⟨_, ht⟩
  have hlinT : HasDerivAt (fun r : ℝ ↦ beta * r) beta t := by
    simpa using (hasDerivAt_id t).const_mul beta
  have hfn : (fun r ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x r i) =
      fun r ↦ ((s : ℂ)⁻¹ ^ m) * polarizeCoeff a b i *
        polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) m (s * x) (beta * r) (polarizeIndex i) :=
    funext fun r ↦ polarizeJet_apply_scale a b _ m x r i
  rw [hfn]
  refine (((ht (polarizeIndex i)).scomp t hlinT).const_mul
    (((s : ℂ)⁻¹ ^ m) * polarizeCoeff a b i)).congr_deriv ?_
  have hcommV := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2)
    (laxV (planeWaveU a b) (planeWaveV a b) lam1 x t)
    (laxV unitPlaneWaveU 0 ((2 / 3 : ℂ) * I) (s * x) (beta * t)) (beta : ℂ) m x t
    (polarizeVec_mulVec_laxV hbeta ((2 / 3 : ℂ) * I) x t _) i
  rw [Pi.add_apply, Pi.add_apply]
  change _ = (laxV (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
      polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t) i +
    (if 1 ≤ m then
      laxVFirstOrder (planeWaveU a b) (planeWaveV a b) lam1 x t *ᵥ
        polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 1) x t
    else 0) i +
    (if 2 ≤ m then
      laxVSecondOrder *ᵥ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) (m - 2) x t
    else 0) i
  rw [hcommV]
  split_ifs with hm1 hm2
  · have hcommV1 := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2)
      (laxVFirstOrder (planeWaveU a b) (planeWaveV a b) lam1 x t)
      (laxVFirstOrder unitPlaneWaveU 0 ((2 / 3 : ℂ) * I) (s * x) (beta * t)) (s : ℂ) (m - 1) x t
      (polarizeVec_mulVec_laxVFirstOrder hbeta ((2 / 3 : ℂ) * I) x t _) i
    have hcommV2 := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2)
      laxVSecondOrder laxVSecondOrder 1 (m - 2) x t
      (by simpa using polarizeVec_mulVec_laxVSecondOrder a b _) i
    rw [hcommV1, hcommV2, inv_pow_sub_one hs_ne m hm1, inv_pow_sub_two hs_ne m hm2]
    simp only [real_smul, hs_sq]
    dsimp only [s, beta]
    ring
  · have hcommV1 := polarizeJet_mulVec_comm (scalarRogueJet3 c1 d1 c2 d2)
      (laxVFirstOrder (planeWaveU a b) (planeWaveV a b) lam1 x t)
      (laxVFirstOrder unitPlaneWaveU 0 ((2 / 3 : ℂ) * I) (s * x) (beta * t)) (s : ℂ) (m - 1) x t
      (polarizeVec_mulVec_laxVFirstOrder hbeta ((2 / 3 : ℂ) * I) x t _) i
    rw [hcommV1, inv_pow_sub_one hs_ne m hm1]
    simp only [Pi.zero_apply, real_smul, hs_sq]
    dsimp only [s, beta]
    ring
  · omega
  · simp only [Pi.zero_apply, real_smul, hs_sq]
    dsimp only [s, beta]
    ring

private lemma polarizeJet_isManakovLaxJetAt {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) (x t : ℝ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    IsManakovLaxJetAt (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) 3 x t := by
  rw [isManakovLaxJetAt_iff]
  exact fun m hm ↦ ⟨polarizeJet_laxU hbeta c1 d1 c2 d2 x t m hm,
    polarizeJet_laxV hbeta c1 d1 c2 d2 x t m hm⟩

/-! ### Global Smoothness and Non-Degeneracy of Iterated Darboux Rogue Jets -/

private lemma darbouxStepJet_zero_ne_zero (lam1 : ℂ) (J : ℕ → ℝ → ℝ → Fin 3 → ℂ)
    (x t : ℝ) (hv : J 0 x t ≠ 0) :
    darbouxStepJet lam1 J 0 x t ≠ 0 := by
  intro h0
  set v : Fin 3 → ℂ := J 0 x t
  set w : Fin 3 → ℂ := J 1 x t
  have hnorm_pos : 0 < vecNormSq v := vecNormSq_pos_iff.mpr hv
  have hnorm_ne : ((vecNormSq v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hsum_v :
      star (v 0) * v 0 + star (v 1) * v 1 + star (v 2) * v 2 = ((vecNormSq v : ℝ) : ℂ) := by
    rw [vecNormSq_def]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.conj_mul', RCLike.star_def]
  have hdot : star v ⬝ᵥ (darbouxStepJet lam1 J 0 x t) = ((vecNormSq v : ℝ) : ℂ) := by
    have hring :
        star v ⬝ᵥ (darbouxStepJet lam1 J 0 x t) =
          (lam1 - star lam1) *
              ((star (v 0) * w 0 + star (v 1) * w 1 + star (v 2) * w 2) *
                (1 - (star (v 0) * v 0 + star (v 1) * v 1 + star (v 2) * v 2) /
                  ((vecNormSq v : ℝ) : ℂ))) +
            (star (v 0) * v 0 + star (v 1) * v 1 + star (v 2) * v 2) := by
      rw [darbouxStepJet_def, darbouxMatrixAtBase_def, darbouxMatrix_def]
      simp only [dotProduct, Pi.add_apply, Pi.star_apply, Matrix.mulVec, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, rankOneProj_apply, smul_eq_mul, Fin.sum_univ_three,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      ring
    rw [hring, hsum_v, div_self hnorm_ne]
    ring
  rw [h0] at hdot
  simp only [dotProduct_zero] at hdot
  exact hnorm_ne hdot.symm

private lemma contDiff_star_comp {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun p ↦ star (f p)) := by
  have heq : (fun p ↦ star (f p)) = fun p ↦ Complex.conjCLE (f p) := rfl
  rw [heq]
  exact Complex.conjCLE.contDiff.comp hf

private lemma contDiff_ofReal_comp {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun p ↦ (f p : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_div_comp {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (h0 : ∀ p, g p ≠ 0) :
    ContDiff ℝ ⊤ (fun p ↦ f p / g p) := by
  have heq : (fun p ↦ f p / g p) = fun p ↦ f p * (g p)⁻¹ := by
    funext p; rw [div_eq_mul_inv]
  rw [heq]
  exact hf.mul (hg.inv h0)

private lemma contDiff_vecNormSq_comp {R : ℝ × ℝ → Fin 3 → ℂ}
    (hR : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun p ↦ R p i)) :
    ContDiff ℝ ⊤ (fun p ↦ ((vecNormSq (R p) : ℝ) : ℂ)) := by
  have heq :
      (fun p ↦ ((vecNormSq (R p) : ℝ) : ℂ)) =
        fun p ↦ star (R p 0) * R p 0 + star (R p 1) * R p 1 + star (R p 2) * R p 2 := by
    funext p
    rw [vecNormSq_def]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.conj_mul', RCLike.star_def]
  rw [heq]
  exact (((contDiff_star_comp (hR 0)).mul (hR 0)).add
    ((contDiff_star_comp (hR 1)).mul (hR 1))).add
    ((contDiff_star_comp (hR 2)).mul (hR 2))

private lemma contDiff_polarizeJet_base {a b : ℝ} (c1 d1 c2 d2 : ℝ) (m : ℕ) (i : Fin 3) :
    ContDiff ℝ ⊤
      (Function.uncurry (fun x t ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t i)) := by
  have hc (z : ℂ) : ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ z) := contDiff_const
  have hX : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((Real.sqrt (a ^ 2 + b ^ 2) * p.1 : ℝ) : ℂ)) :=
    contDiff_ofReal_comp ((contDiff_const (c := Real.sqrt (a ^ 2 + b ^ 2))).mul contDiff_fst)
  have hT : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ)) :=
    contDiff_ofReal_comp ((contDiff_const (c := a ^ 2 + b ^ 2)).mul contDiff_snd)
  have hIT : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ)) :=
    (hc I).mul hT
  have hW0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      ((Real.sqrt (a ^ 2 + b ^ 2) * p.1 : ℝ) : ℂ) + I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ)) :=
    hX.add hIT
  have hW1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)) :=
    (hIT.add (hc (c1 : ℂ))).add (hc (I * (d1 : ℂ)))
  have hW2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (c2 : ℂ) + I * (d2 : ℂ)) :=
    hc ((c2 : ℂ) + I * (d2 : ℂ))
  have hscale : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      Complex.exp ((((Real.sqrt (a ^ 2 + b ^ 2) * p.1 : ℝ) : ℂ) +
        I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ)) / 3)) :=
    Complex.contDiff_exp.comp (hW0.div_const 3)
  have hep : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      Complex.exp (I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ) / 2)) :=
    Complex.contDiff_exp.comp (hIT.div_const 2)
  have hem : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      Complex.exp (-I * (((a ^ 2 + b ^ 2) * p.2 : ℝ) : ℂ) / 2)) :=
    Complex.contDiff_exp.comp (((hc (-I)).mul hT).div_const 2)
  have hpoly2 :
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRoguePoly c1 d1 c2 d2 2 (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).1) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRoguePoly c1 d1 c2 d2 2 (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).2) := by
    simp only [scalarRoguePoly_two_eq]
    refine ⟨?_, ?_⟩
    · exact ((((((((((((((hc (1 / 15)).mul (hW0.pow 5)).add ((hc (7 / 18)).mul (hW0.pow 4))).add
        ((hc (10 / 9)).mul (hW0.pow 3))).add
        (((hc (8 / 9)).add ((hc 2).mul hW1)).mul (hW0.pow 2))).add
        (((hc (8 / 3)).mul hW1).mul hW0)).add hW1).add ((hc 2).mul hW2)).add
        (((hc (2 / 9)).mul hIT).mul (hW0.pow 3))).add
        (((hc (5 / 9)).mul hIT).mul (hW0.pow 2))).add
        (((hc (10 / 9)).mul hIT).mul hW0)).add
        (((hc (2 / 3)).mul hIT).mul hW1)).add ((hc (1 / 3)).mul hIT)).add
        (((hc (1 / 9)).mul (hIT.pow 2)).mul hW0)).add ((hc (1 / 18)).mul (hIT.pow 2))
    · exact ((((((((((((((hc (1 / 15)).mul (hW0.pow 5)).add ((hc (1 / 18)).mul (hW0.pow 4))).add
        ((hc (4 / 9)).mul (hW0.pow 3))).add
        (((hc (-(2 / 9))).add ((hc 2).mul hW1)).mul (hW0.pow 2))).sub
        (((hc (4 / 3)).mul hW1).mul hW0)).add hW1).add ((hc 2).mul hW2)).add
        (((hc (2 / 9)).mul hIT).mul (hW0.pow 3))).sub
        (((hc (1 / 9)).mul hIT).mul (hW0.pow 2))).add
        (((hc (8 / 9)).mul hIT).mul hW0)).add
        (((hc (2 / 3)).mul hIT).mul hW1)).sub ((hc (1 / 3)).mul hIT)).add
        (((hc (1 / 9)).mul (hIT.pow 2)).mul hW0)).sub ((hc (1 / 18)).mul (hIT.pow 2))
  have hpoly : ∀ k : ℕ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRoguePoly c1 d1 c2 d2 k (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).1) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRoguePoly c1 d1 c2 d2 k (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).2)
    | 0 => by
      simp only [scalarRoguePoly_zero]
      exact ⟨(((hc 2).mul hX).add ((hc (2 * I)).mul hT)).add (hc 1),
        (((hc 2).mul hX).add ((hc (2 * I)).mul hT)).sub (hc 1)⟩
    | 1 => by
      simp only [scalarRoguePoly_one_eq]
      exact ⟨((((((hc (2 / 3)).mul (hW0.pow 3)).add ((hc (5 / 3)).mul (hW0.pow 2))).add
        ((hc (4 / 3)).mul hW0)).add ((hc 2).mul hW1)).add (((hc (2 / 3)).mul hIT).mul hW0)).add
        ((hc (1 / 3)).mul hIT),
        ((((((hc (2 / 3)).mul (hW0.pow 3)).sub ((hc (1 / 3)).mul (hW0.pow 2))).add
        ((hc (2 / 3)).mul hW0)).add ((hc 2).mul hW1)).add (((hc (2 / 3)).mul hIT).mul hW0)).sub
        ((hc (1 / 3)).mul hIT)⟩
    | 2 => hpoly2
    | k + 3 => hpoly2
  have hjet_base : ∀ k : ℕ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRogueJet c1 d1 c2 d2 k (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).1) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRogueJet c1 d1 c2 d2 k (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).2) := by
    intro k
    simp only [scalarRogueJet_eq]
    exact ⟨((hc ((3 / (2 * I)) ^ k)).mul hscale).mul (hpoly k).1 |>.mul hep,
      ((hc ((3 / (2 * I)) ^ k)).mul hscale).mul (hpoly k).2 |>.mul hem⟩
  have hjet3 :
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRogueJet3 c1 d1 c2 d2 m (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).1) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (scalarRogueJet3 c1 d1 c2 d2 m (Real.sqrt (a ^ 2 + b ^ 2) * p.1)
          ((a ^ 2 + b ^ 2) * p.2)).2) := by
    cases m with
    | zero =>
      simp only [scalarRogueJet3_zero_eq]
      exact hjet_base 0
    | succ m =>
      simp only [scalarRogueJet3_succ_eq, Prod.fst_add, Prod.snd_add]
      exact ⟨(hjet_base (m + 1)).1.add (hjet_base m).1,
        (hjet_base (m + 1)).2.add (hjet_base m).2⟩
  have hfn :
      Function.uncurry (fun x t ↦ polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2) m x t i) =
        fun p : ℝ × ℝ ↦ polarizeVec a b
          (((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ m) • scalarRogueJet3 c1 d1 c2 d2 m
            (Real.sqrt (a ^ 2 + b ^ 2) * p.1) ((a ^ 2 + b ^ 2) * p.2)) i := rfl
  rw [hfn]
  fin_cases i
  · simp only [polarizeVec_eq, Prod.smul_fst, smul_eq_mul]
    exact (hc ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ m)).mul hjet3.1
  · simp only [polarizeVec_eq, Prod.smul_snd, smul_eq_mul]
    exact (hc ((a : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))).mul
      ((hc ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ m)).mul hjet3.2)
  · simp only [polarizeVec_eq, Prod.smul_snd, smul_eq_mul]
    exact (hc ((b : ℂ) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))).mul
      ((hc ((Real.sqrt (a ^ 2 + b ^ 2) : ℂ)⁻¹ ^ m)).mul hjet3.2)

private lemma iteratedGeneralizedDarboux_smooth_and_nondeg {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    ∀ k : ℕ,
      let st := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) k
      ContDiff ℝ ⊤ (Function.uncurry st.1) ∧
      ContDiff ℝ ⊤ (Function.uncurry st.2.1) ∧
      (∀ m : ℕ, ∀ i : Fin 3, ContDiff ℝ ⊤ (Function.uncurry (fun x t ↦ st.2.2 m x t i))) ∧
      (∀ x t : ℝ, st.2.2 0 x t ≠ 0)
  | 0 => by
    dsimp only
    rw [iteratedGeneralizedDarboux_zero]
    refine ⟨?_, ?_, fun m i ↦ contDiff_polarizeJet_base c1 d1 c2 d2 m i, fun x t h0 ↦ ?_⟩
    · have heq : Function.uncurry (planeWaveU a b) =
          fun p : ℝ × ℝ ↦ (a : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (p.2 : ℂ)) := rfl
      rw [heq]
      exact contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (contDiff_ofReal_comp contDiff_snd)))
    · have heq : Function.uncurry (planeWaveV a b) =
          fun p : ℝ × ℝ ↦ (b : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (p.2 : ℂ)) := rfl
      rw [heq]
      exact contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (contDiff_ofReal_comp contDiff_snd)))
    · have hc0 := congrFun h0 0
      have hc1 := congrFun h0 1
      have hc2 := congrFun h0 2
      simp only [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3_zero_eq, scalarRogueJet_eq,
        scalarRoguePoly_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Pi.zero_apply, pow_zero, one_smul] at hc0 hc1 hc2
      have hexp1 : Complex.exp ((((Real.sqrt (a ^ 2 + b ^ 2) * x : ℝ) : ℂ) +
          I * (((a ^ 2 + b ^ 2) * t : ℝ) : ℂ)) / 3) ≠ 0 := Complex.exp_ne_zero _
      have hexp2 : Complex.exp (I * (((a ^ 2 + b ^ 2) * t : ℝ) : ℂ) / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      have hexp3 : Complex.exp (-I * (((a ^ 2 + b ^ 2) * t : ℝ) : ℂ) / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      have hs_ne : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr fun hs0 ↦ hbeta ?_
        have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        rw [hs0] at hsq; linarith
      have hp_zero :
          2 * ((Real.sqrt (a ^ 2 + b ^ 2) * x : ℝ) : ℂ) +
            2 * I * (((a ^ 2 + b ^ 2) * t : ℝ) : ℂ) + 1 = 0 := by
        rcases mul_eq_zero.mp hc0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exfalso; exact mul_ne_zero one_ne_zero hexp1 h3
          · exact h4
        · exfalso; exact hexp2 h2
      have hm_ne :
          2 * ((Real.sqrt (a ^ 2 + b ^ 2) * x : ℝ) : ℂ) +
            2 * I * (((a ^ 2 + b ^ 2) * t : ℝ) : ℂ) - 1 ≠ 0 := by
        intro hm0
        have h2 : (2 : ℂ) = 0 := by linear_combination hp_zero - hm0
        norm_num at h2
      have ha0 : (a : ℂ) = 0 := by
        rcases mul_eq_zero.mp hc1 with h1 | h2
        · exact div_eq_zero_iff.mp h1 |>.resolve_right hs_ne
        · rcases mul_eq_zero.mp h2 with h3 | h4
          · rcases mul_eq_zero.mp h3 with h5 | h6
            · exfalso; exact mul_ne_zero one_ne_zero hexp1 h5
            · exfalso; exact hm_ne h6
          · exfalso; exact hexp3 h4
      have hb0 : (b : ℂ) = 0 := by
        rcases mul_eq_zero.mp hc2 with h1 | h2
        · exact div_eq_zero_iff.mp h1 |>.resolve_right hs_ne
        · rcases mul_eq_zero.mp h2 with h3 | h4
          · rcases mul_eq_zero.mp h3 with h5 | h6
            · exfalso; exact mul_ne_zero one_ne_zero hexp1 h5
            · exfalso; exact hm_ne h6
          · exfalso; exact hexp3 h4
      have har : a = 0 := Complex.ofReal_eq_zero.mp ha0
      have hbr : b = 0 := Complex.ofReal_eq_zero.mp hb0
      exact hbeta (by simp [har, hbr])
  | k + 1 => by
    dsimp only
    rcases iteratedGeneralizedDarboux_smooth_and_nondeg hbeta c1 d1 c2 d2 k with
      ⟨ihU, ihV, ihJ, ihne⟩
    rw [iteratedGeneralizedDarboux_succ_eq]
    dsimp only
    set s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    set lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    set st := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) k
    have hden_ne : ∀ p : ℝ × ℝ, ((vecNormSq (st.2.2 0 p.1 p.2) : ℝ) : ℂ) ≠ 0 := by
      intro p
      exact Complex.ofReal_ne_zero.mpr (vecNormSq_pos_iff.mpr (ihne p.1 p.2)).ne'
    have hden_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((vecNormSq (st.2.2 0 p.1 p.2) : ℝ) : ℂ)) :=
      contDiff_vecNormSq_comp (fun i ↦ ihJ 0 i)
    refine ⟨?_, ?_, fun m i ↦ ?_, fun x t ↦ darbouxStepJet_zero_ne_zero lam1 st.2.2 x t (ihne x t)⟩
    · have heq : Function.uncurry (darbouxFieldU st.1 lam1 (st.2.2 0)) =
          fun p : ℝ × ℝ ↦ st.1 p.1 p.2 +
            3 * I * (lam1 - star lam1) * (st.2.2 0 p.1 p.2 0 * star (st.2.2 0 p.1 p.2 1) /
              ((vecNormSq (st.2.2 0 p.1 p.2) : ℝ) : ℂ)) := by
        funext p; rw [Function.uncurry, darbouxFieldU_def, darbouxStepU_def]
      rw [heq]
      exact ihU.add ((contDiff_const (c := 3 * I * (lam1 - star lam1))).mul (contDiff_div_comp
        ((ihJ 0 0).mul (contDiff_star_comp (ihJ 0 1)))
        hden_cd hden_ne))
    · have heq : Function.uncurry (darbouxFieldV st.2.1 lam1 (st.2.2 0)) =
          fun p : ℝ × ℝ ↦ st.2.1 p.1 p.2 +
            3 * I * (lam1 - star lam1) * (st.2.2 0 p.1 p.2 0 * star (st.2.2 0 p.1 p.2 2) /
              ((vecNormSq (st.2.2 0 p.1 p.2) : ℝ) : ℂ)) := by
        funext p; rw [Function.uncurry, darbouxFieldV_def, darbouxStepV_def]
      rw [heq]
      exact ihV.add ((contDiff_const (c := 3 * I * (lam1 - star lam1))).mul (contDiff_div_comp
        ((ihJ 0 0).mul (contDiff_star_comp (ihJ 0 2)))
        hden_cd hden_ne))
    · have heq : Function.uncurry (fun x t ↦ darbouxStepJet lam1 st.2.2 m x t i) =
          fun p : ℝ × ℝ ↦
            (lam1 - star lam1) * (st.2.2 (m + 1) p.1 p.2 i -
              st.2.2 0 p.1 p.2 i *
                (star (st.2.2 0 p.1 p.2 0) * st.2.2 (m + 1) p.1 p.2 0 +
                 star (st.2.2 0 p.1 p.2 1) * st.2.2 (m + 1) p.1 p.2 1 +
                 star (st.2.2 0 p.1 p.2 2) * st.2.2 (m + 1) p.1 p.2 2) /
                ((vecNormSq (st.2.2 0 p.1 p.2) : ℝ) : ℂ)) +
            st.2.2 m p.1 p.2 i := by
        funext p
        rw [Function.uncurry, darbouxStepJet_def, darbouxMatrixAtBase_def, darbouxMatrix_def]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases i <;> simp <;> ring
      rw [heq]
      have hdot_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
          star (st.2.2 0 p.1 p.2 0) * st.2.2 (m + 1) p.1 p.2 0 +
          star (st.2.2 0 p.1 p.2 1) * st.2.2 (m + 1) p.1 p.2 1 +
          star (st.2.2 0 p.1 p.2 2) * st.2.2 (m + 1) p.1 p.2 2) :=
        (((contDiff_star_comp (ihJ 0 0)).mul (ihJ (m + 1) 0)).add
          ((contDiff_star_comp (ihJ 0 1)).mul (ihJ (m + 1) 1))).add
          ((contDiff_star_comp (ihJ 0 2)).mul (ihJ (m + 1) 2))
      exact (contDiff_const.mul ((ihJ (m + 1) i).sub
        (contDiff_div_comp ((ihJ 0 i).mul hdot_cd) hden_cd hden_ne))).add (ihJ m i)

private lemma isManakovRegularAt_of_contDiff {u v : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ⊤ (Function.uncurry u)) (hv : ContDiff ℝ ⊤ (Function.uncurry v))
    (x t : ℝ) :
    IsManakovRegularAt u v x t := by
  rw [isManakovRegularAt_iff]
  have hux : ContDiff ℝ ⊤ (fun y ↦ u y t) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hvx : ContDiff ℝ ⊤ (fun y ↦ v y t) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  have hut : ContDiff ℝ ⊤ (fun s ↦ u x s) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hvt : ContDiff ℝ ⊤ (fun s ↦ v x s) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hpxu : (fun y ↦ partialX u y t) = deriv (fun y ↦ u y t) := by
    funext y; rw [partialX_def]
  have hpxv : (fun y ↦ partialX v y t) = deriv (fun y ↦ v y t) := by
    funext y; rw [partialX_def]
  refine ⟨(hux.differentiable (by simp)).differentiableAt,
    (hvx.differentiable (by simp)).differentiableAt, ?_, ?_,
    (hut.differentiable (by simp)).differentiableAt,
    (hvt.differentiable (by simp)).differentiableAt⟩
  · rw [hpxu]
    exact ((hux.of_le (by simp)).differentiable_deriv_two).differentiableAt
  · rw [hpxv]
    exact ((hvx.of_le (by simp)).differentiable_deriv_two).differentiableAt

private lemma isManakovSolution_iterated_polarize {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) (N : ℕ) (hN : N ≤ 3) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    let stN := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) N
    IsManakovSolution stN.1 stN.2.1 := by
  intro s lam1 stN
  rw [isManakovSolution_iff]
  intro x t
  have hsm := iteratedGeneralizedDarboux_smooth_and_nondeg hbeta c1 d1 c2 d2
  refine iteratedGeneralizedDarboux_preserves_manakov N
    ((isManakovSolution_iff.mp (isManakovSolution_planeWave a b)) x t)
    (fun j hj ↦ ?_)
    (isManakovRegularAt_of_contDiff (hsm N).1 (hsm N).2.1 x t)
  rcases hsm j with ⟨hUj, hVj, hJj, hnej⟩
  have hc2 : ContDiffAt ℝ 2 (Function.uncurry
      ((iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0)) (x, t) := by
    have hcomp :
        Function.uncurry ((iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
          (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0) =
          fun p : ℝ × ℝ ↦ ![
            (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
              (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 0,
            (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
              (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 1,
            (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
              (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 2] := by
      funext p; ext i; fin_cases i <;> rfl
    rw [hcomp]
    have hpi : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![
        (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
          (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 0,
        (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
          (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 1,
        (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
          (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.2 0 p.1 p.2 2]) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hJj 0 0
      · exact hJj 0 1
      · exact hJj 0 2
    exact (hpi.of_le (by simp)).contDiffAt
  refine ⟨isManakovRegularAt_of_contDiff hUj hVj x t, hc2, hnej x t,
    Filter.Eventually.of_forall fun p ↦ ?_⟩
  have hux : ContDiff ℝ ⊤ (fun y ↦
      (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).1 y p.2) :=
    hUj.comp (contDiff_id.prodMk contDiff_const)
  have hvx : ContDiff ℝ ⊤ (fun y ↦
      (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) j).2.1 y p.2) :=
    hVj.comp (contDiff_id.prodMk contDiff_const)
  have hjet3 := polarizeJet_isManakovLaxJetAt hbeta c1 d1 c2 d2 p.1 p.2
  dsimp only at hjet3
  refine ⟨(hux.differentiable (by simp)).differentiableAt,
    (hvx.differentiable (by simp)).differentiableAt, hnej p.1 p.2, ?_⟩
  refine iteratedGeneralizedDarboux_lax_solution j
    (isManakovLaxJetAt_iff.mpr fun m hm ↦ (isManakovLaxJetAt_iff.mp hjet3) m (by omega))
    (fun l hl ↦ ?_)
  rcases hsm l with ⟨hUl, hVl, _, hnel⟩
  have hux_l : ContDiff ℝ ⊤ (fun y ↦
      (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) l).1 y p.2) :=
    hUl.comp (contDiff_id.prodMk contDiff_const)
  have hvx_l : ContDiff ℝ ⊤ (fun y ↦
      (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) l).2.1 y p.2) :=
    hVl.comp (contDiff_id.prodMk contDiff_const)
  exact ⟨(hux_l.differentiable (by simp)).differentiableAt,
    (hvx_l.differentiable (by simp)).differentiableAt, hnel p.1 p.2⟩

/-- For `(a, b) ≠ (0, 0)`, the vector second-order rogue wave `(rogueWaveU2 a b c1 d1,
rogueWaveV2 a b c1 d1)` is an exact global solution of the focusing Manakov system for all free
parameters `c₁, d₁ : ℝ`. -/
theorem isManakovSolution_rogueWave2 {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0) (c1 d1 : ℝ) :
    IsManakovSolution (rogueWaveU2 a b c1 d1) (rogueWaveV2 a b c1 d1) := by
  have heq := rogueWave2_eq_iteratedGeneralizedDarboux hbeta c1 d1 0 0
  dsimp only at heq
  rw [← heq.1, ← heq.2]
  exact isManakovSolution_iterated_polarize hbeta c1 d1 0 0 2 (by norm_num)

/-! ### Third-Order Rogue Wave (`N = 3`) -/

/-- First component `u[3](x, t)` of the vector third-order rogue wave solution with four free
real parameters `(c₁, d₁, c₂, d₂)`. -/
@[expose] noncomputable def rogueWaveU3 (a b c1 d1 c2 d2 x t : ℝ) : ℂ :=
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
  (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
    (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) 3).1 x t

/-- Second component `v[3](x, t)` of the vector third-order rogue wave solution with four free
real parameters `(c₁, d₁, c₂, d₂)`. -/
@[expose] noncomputable def rogueWaveV3 (a b c1 d1 c2 d2 x t : ℝ) : ℂ :=
  let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
  (iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
    (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) 3).2.1 x t

/-- For `(a, b) ≠ (0, 0)`, the vector third-order rogue wave `(rogueWaveU3 a b c1 d1 c2 d2,
rogueWaveV3 a b c1 d1 c2 d2)` is an exact global solution of the focusing Manakov system for all
four free parameters `c₁, d₁, c₂, d₂ : ℝ`. -/
theorem isManakovSolution_rogueWave3 {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) :
    IsManakovSolution (rogueWaveU3 a b c1 d1 c2 d2) (rogueWaveV3 a b c1 d1 c2 d2) :=
  isManakovSolution_iterated_polarize hbeta c1 d1 c2 d2 3 le_rfl

/-- Crest amplification at the origin `(0, 0)`: for `c₁ = d₁ = c₂ = d₂ = 0`, the third-order
vector rogue wave amplifies the background plane-wave amplitudes `|a|` and `|b|` by `7`. -/
theorem norm_rogueWave3_origin (a b : ℝ) :
    ‖rogueWaveU3 a b 0 0 0 0 0 0‖ = 7 * |a| ∧ ‖rogueWaveV3 a b 0 0 0 0 0 0‖ = 7 * |b| := by
  by_cases hbeta : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha; subst hb
    have hlam0 : (Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) : ℂ) * ((2 / 3 : ℂ) * I) = 0 := by
      simp
    have hstep (k : ℕ) :
        (iteratedGeneralizedDarboux (planeWaveU 0 0) (planeWaveV 0 0) 0
          (polarizeJet 0 0 (scalarRogueJet3 0 0 0 0)) k).1 = planeWaveU 0 0 ∧
        (iteratedGeneralizedDarboux (planeWaveU 0 0) (planeWaveV 0 0) 0
          (polarizeJet 0 0 (scalarRogueJet3 0 0 0 0)) k).2.1 = planeWaveV 0 0 := by
      induction k with
      | zero =>
        rw [iteratedGeneralizedDarboux_zero]
        exact ⟨rfl, rfl⟩
      | succ k ih =>
        rw [iteratedGeneralizedDarboux_succ_eq]
        dsimp only
        rw [ih.1, ih.2]
        constructor
        · funext x t
          rw [darbouxFieldU_def, darbouxStepU_def]
          simp
        · funext x t
          rw [darbouxFieldV_def, darbouxStepV_def]
          simp
    dsimp only [rogueWaveU3, rogueWaveV3]
    rw [hlam0, (hstep 3).1, (hstep 3).2]
    simp [planeWaveU_eq, planeWaveV_eq]
  · have hnondeg (j : ℕ) (hj : j < 2) :
        let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) j).2 0 0 0
        ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
      rcases j with _ | _ | j
      · intro φ0
        dsimp only [φ0]
        rw [scalarIteratedDarboux_zero_eq]
        dsimp only
        rw [scalarRogueJet3_zero_eq, scalarRogueJet_eq, scalarRoguePoly_zero]
        norm_num
      · exact scalarIteratedDarboux_one_jet0_ne_zero 0 0 0 0 0 0
      · omega
    have hφ0 : scalarRogueJet 0 0 0 0 0 0 0 = (1, -1) := by
      rw [scalarRogueJet_eq, scalarRoguePoly_zero]; norm_num
    have hφ1 : scalarRogueJet 0 0 0 0 1 0 0 = (0, 0) := by
      ext <;> simp [scalarRogueJet_eq, scalarRoguePoly_one_eq]
    have hφ2 : scalarRogueJet 0 0 0 0 2 0 0 = (0, 0) := by
      ext <;> simp [scalarRogueJet_eq, scalarRoguePoly_two_eq]
    have hJ1_0 :
        (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) 1).2 0 0 0 = (1, -1) := by
      rw [scalarIteratedDarboux_succ_eq, scalarIteratedDarboux_zero_eq]
      dsimp only
      rw [scalarDarbouxStepJet_eq, scalarRogueJet3_zero_eq, scalarRogueJet3_succ_eq]
      simp only [scalarDarbouxAtBase_eq, hφ0, hφ1]
      norm_num
    have hJ1_1 :
        (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) 1).2 1 0 0 = (1, -1) := by
      rw [scalarIteratedDarboux_succ_eq, scalarIteratedDarboux_zero_eq]
      dsimp only
      rw [scalarDarbouxStepJet_eq, scalarRogueJet3_zero_eq, scalarRogueJet3_succ_eq,
        scalarRogueJet3_succ_eq]
      simp only [scalarDarbouxAtBase_eq, hφ0, hφ1, hφ2]
      norm_num
    have hJ2_0 :
        (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) 2).2 0 0 0 = (1, -1) := by
      have hst :
          (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
            (scalarRogueJet3 0 0 0 0) 2).2 0 0 0 =
            scalarDarbouxStepJet ((2 / 3 : ℂ) * I)
              (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
                (scalarRogueJet3 0 0 0 0) 1).2 0 0 0 := rfl
      rw [hst, scalarDarbouxStepJet_eq, hJ1_0, hJ1_1, scalarDarbouxAtBase_eq]
      norm_num
    have hU2_0 :
        (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) 2).1 0 0 = 5 := by
      rw [scalarRogueWave2_eq_darboux 0 0 0 0, scalarRogueWave2_eq]
      dsimp only
      have h1 : scalarRogueWave1 0 0 = 3 := by
        rw [scalarRogueWave1_eq]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.ofReal_one, div_one]
        norm_num
      have hq : scalarSecondJetPoly 0 0 0 0 = (1, -1) := by
        rw [scalarSecondJetPoly_eq]; ext <;> simp
      rw [h1, hq]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_neg, star_one,
        norm_one, norm_neg, one_pow]
      norm_num
    have hnondeg3 (j : ℕ) (hj : j < 3) :
        let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) j).2 0
            (Real.sqrt (a ^ 2 + b ^ 2) * 0) ((a ^ 2 + b ^ 2) * 0)
        ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
      simp only [mul_zero]
      rcases j with _ | _ | _ | j
      · exact hnondeg 0 (by omega)
      · exact hnondeg 1 (by omega)
      · rw [hJ2_0]
        norm_num
      · omega
    have hpol3 := iteratedGeneralizedDarboux_polarize hbeta ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 0 0 0 0) 3 0 0 hnondeg3
    have hU3_0 :
        (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
          (scalarRogueJet3 0 0 0 0) 3).1 0 0 = 7 := by
      have hst :
          (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
            (scalarRogueJet3 0 0 0 0) 3).1 0 0 =
            scalarDarbouxField
              (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
                (scalarRogueJet3 0 0 0 0) 2).1
              ((2 / 3 : ℂ) * I)
              ((scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
                (scalarRogueJet3 0 0 0 0) 2).2 0) 0 0 := rfl
      rw [hst, scalarDarbouxField_eq, hU2_0, hJ2_0]
      simp only [star_mul, Complex.star_def, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I,
        norm_one, norm_neg]
      norm_num
      ring_nf
      rw [I_sq]
      norm_num
    constructor
    · dsimp only [rogueWaveU3]
      rw [hpol3.1, polarizeFieldU_eq]
      simp only [mul_zero, hU3_0, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
      ring
    · dsimp only [rogueWaveV3]
      rw [hpol3.2.1, polarizeFieldV_eq]
      simp only [mul_zero, hU3_0, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
      ring

/-! ### Component Proportionality Across Rogue Wave Orders -/

private lemma iteratedGeneralizedDarboux_proportional (a b c1 d1 c2 d2 : ℝ) :
    ∀ k : ℕ,
      let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
      let st := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
        (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) k
      (∀ x t : ℝ, (b : ℂ) * st.1 x t = (a : ℂ) * st.2.1 x t) ∧
      (∀ m : ℕ, ∀ x t : ℝ, (b : ℂ) * st.2.2 m x t 1 = (a : ℂ) * st.2.2 m x t 2)
  | 0 => by
    intro s lam1 st
    dsimp only [st]
    rw [iteratedGeneralizedDarboux_zero]
    constructor
    · intro x t; simp [planeWaveU_eq, planeWaveV_eq]; ring
    · intro m x t; simp [polarizeJet_eq, polarizeVec_eq]; ring
  | k + 1 => by
    intro s lam1 st
    rcases iteratedGeneralizedDarboux_proportional a b c1 d1 c2 d2 k with ⟨ihF, ihJ⟩
    dsimp only [st]
    rw [iteratedGeneralizedDarboux_succ_eq]
    dsimp only
    set st_k := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) k
    constructor
    · intro x t
      rw [darbouxFieldU_def, darbouxStepU_def, darbouxFieldV_def, darbouxStepV_def]
      have h12 := ihJ 0 x t
      have hstar : (b : ℂ) * star (st_k.2.2 0 x t 1) = (a : ℂ) * star (st_k.2.2 0 x t 2) := by
        have h := congrArg star h12
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h
      have hf := ihF x t
      linear_combination hf +
        (3 * I * (lam1 - star lam1) * st_k.2.2 0 x t 0 /
          (vecNormSq (st_k.2.2 0 x t) : ℂ)) * hstar
    · intro m x t
      rw [darbouxStepJet_def, darbouxMatrixAtBase_def, darbouxMatrix_def]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, rankOneProj_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
        Fin.reduceEq, ite_true, ite_false]
      have h0 := ihJ 0 x t
      have hm := ihJ m x t
      have hm1 := ihJ (m + 1) x t
      set c : ℂ := lam1 - star lam1
      set d : ℂ := (vecNormSq (st_k.2.2 0 x t) : ℂ)
      set r0 := st_k.2.2 0 x t 0
      set s0 := st_k.2.2 0 x t 1
      set w0 := st_k.2.2 0 x t 2
      set r1 := st_k.2.2 (m + 1) x t 0
      set s1 := st_k.2.2 (m + 1) x t 1
      set w1 := st_k.2.2 (m + 1) x t 2
      linear_combination hm + c * hm1 -
        (c * (star r0 * r1 + star s0 * s1 + star w0 * w1) / d) * h0

private lemma rogueWaveU1_eq (a b x t : ℝ) :
    rogueWaveU1 a b x t = polarizeFieldU a b scalarRogueWave1 x t := rfl

private lemma rogueWaveV1_eq (a b x t : ℝ) :
    rogueWaveV1 a b x t = polarizeFieldV a b scalarRogueWave1 x t := rfl

private lemma rogueWaveU2_eq (a b c1 d1 x t : ℝ) :
    rogueWaveU2 a b c1 d1 x t = polarizeFieldU a b (scalarRogueWave2 c1 d1) x t := rfl

private lemma rogueWaveV2_eq (a b c1 d1 x t : ℝ) :
    rogueWaveV2 a b c1 d1 x t = polarizeFieldV a b (scalarRogueWave2 c1 d1) x t := rfl

/-- Component proportionality for the first-order vector rogue wave (Section 3 remark after
Equation (32)): `b u[1](x, t) = a v[1](x, t)` for all `a, b, x, t : ℝ`. -/
theorem rogueWave1_proportional (a b x t : ℝ) :
    (b : ℂ) * rogueWaveU1 a b x t = (a : ℂ) * rogueWaveV1 a b x t := by
  rw [rogueWaveU1_eq, rogueWaveV1_eq, polarizeFieldU_eq, polarizeFieldV_eq]
  ring

/-- Component proportionality for the second-order vector rogue wave: `b u[2](x, t) = a v[2](x, t)`
for all `a, b, c₁, d₁, x, t : ℝ`. -/
theorem rogueWave2_proportional (a b c1 d1 x t : ℝ) :
    (b : ℂ) * rogueWaveU2 a b c1 d1 x t = (a : ℂ) * rogueWaveV2 a b c1 d1 x t := by
  rw [rogueWaveU2_eq, rogueWaveV2_eq, polarizeFieldU_eq, polarizeFieldV_eq]
  ring

/-- Component proportionality for the third-order vector rogue wave (Section 4):
`b u[3](x, t) = a v[3](x, t)` for all `a, b, c₁, d₁, c₂, d₂, x, t : ℝ`. -/
theorem rogueWave3_proportional (a b c1 d1 c2 d2 x t : ℝ) :
    (b : ℂ) * rogueWaveU3 a b c1 d1 c2 d2 x t = (a : ℂ) * rogueWaveV3 a b c1 d1 c2 d2 x t :=
  (iteratedGeneralizedDarboux_proportional a b c1 d1 c2 d2 3).1 x t

end Papers.arxiv_1605_06132
