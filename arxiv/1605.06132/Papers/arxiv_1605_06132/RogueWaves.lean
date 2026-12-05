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

public import Papers.arxiv_1605_06132.RogueWavesSeed

/-!
# First- and Second-Order Vector Rogue Waves of the Manakov System

Constructs the explicit first- and second-order vector rogue wave solutions `(u[1], v[1])` and
`(u[2], v[2])` of the focusing Manakov system from the `N`-step generalized Darboux hierarchy at
`λ₁ = (2/3) i √(a² + b²)` (Section 3, Equation (32) and prose construction for order 2),
establishes their exact identification with steps `1` and `2` of `iteratedGeneralizedDarboux`,
proves `IsManakovSolution` for the first-order rogue wave, and establishes the origin crest
amplification factors `3` and `5` at `(x, t) = (0, 0)` when the free shift parameters vanish.

## Main declarations

- `Papers.arxiv_1605_06132.scalarRogueJet3`
- `Papers.arxiv_1605_06132.isManakovLaxJetAt_scalarRogueJet3`
- `Papers.arxiv_1605_06132.scalarRogueWave1`
- `Papers.arxiv_1605_06132.rogueWaveU1`, `Papers.arxiv_1605_06132.rogueWaveV1`
- `Papers.arxiv_1605_06132.scalarRogueWave1_eq_darboux`
- `Papers.arxiv_1605_06132.rogueWave1_eq_iteratedGeneralizedDarboux`
- `Papers.arxiv_1605_06132.isManakovSolution_rogueWave1`
- `Papers.arxiv_1605_06132.norm_rogueWave1_origin`
- `Papers.arxiv_1605_06132.scalarSecondJetPoly`
- `Papers.arxiv_1605_06132.scalarRogueWave2`
- `Papers.arxiv_1605_06132.rogueWaveU2`, `Papers.arxiv_1605_06132.rogueWaveV2`
- `Papers.arxiv_1605_06132.scalarRogueWave2_eq_darboux`
- `Papers.arxiv_1605_06132.rogueWave2_eq_iteratedGeneralizedDarboux`
- `Papers.arxiv_1605_06132.norm_rogueWave2_origin`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 3 (Equation (32) and prose construction of higher-order
  rogue waves) and Section 6 (Appendix).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

private lemma polarizeJet_eq (a b : ℝ) (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (m : ℕ) (x t : ℝ) :
    polarizeJet a b φ m x t =
      let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let beta : ℝ := a ^ 2 + b ^ 2
      polarizeVec a b (((s : ℂ)⁻¹ ^ m) • φ m (s * x) (beta * t)) := rfl

private lemma polarizeVec_eq (a b : ℝ) (v : ℂ × ℂ) :
    polarizeVec a b v =
      let s : ℂ := (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
      ![v.1, ((a : ℂ) / s) * v.2, ((b : ℂ) / s) * v.2] := rfl

private lemma polarizeFieldU_eq (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    polarizeFieldU a b U x t =
      (a : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t) := rfl

private lemma polarizeFieldV_eq (a b : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    polarizeFieldV a b U x t =
      (b : ℂ) * U (Real.sqrt (a ^ 2 + b ^ 2) * x) ((a ^ 2 + b ^ 2) * t) := rfl

private lemma unitPlaneWaveU_eq (X T : ℝ) :
    unitPlaneWaveU X T = Complex.exp (I * (T : ℂ)) := rfl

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
              E0 * (-C2 + D2) + E1 * (-C1 + D1) + E2 * (-C0 + D0)) := rfl

private lemma scalarRoguePoly_one_eq (c1 d1 c2 d2 X T : ℝ) :
    scalarRoguePoly c1 d1 c2 d2 1 X T =
      let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
      let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
      ((2 / 3 : ℂ) * W0 ^ 3 + (5 / 3 : ℂ) * W0 ^ 2 + (4 / 3 : ℂ) * W0 +
        2 * W1 + (2 / 3 : ℂ) * (I * (T : ℂ)) * W0 + (1 / 3 : ℂ) * (I * (T : ℂ)),
       (2 / 3 : ℂ) * W0 ^ 3 - (1 / 3 : ℂ) * W0 ^ 2 + (2 / 3 : ℂ) * W0 +
        2 * W1 + (2 / 3 : ℂ) * (I * (T : ℂ)) * W0 - (1 / 3 : ℂ) * (I * (T : ℂ))) := by
  rw [scalarRoguePoly_eq]
  simp only
  ext <;> ring

private lemma norm_exp_scale_sq (X T : ℝ) :
    ‖Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)‖ ^ 2 = Real.exp (2 * X / 3) := by
  have hre : (((X : ℂ) + I * (T : ℂ)) / 3).re = X / 3 := by
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
  rw [Complex.norm_exp, hre, ← Real.exp_nat_mul]
  congr 1; ring

private lemma norm_exp_half_it (T : ℝ) :
    ‖Complex.exp (I * (T : ℂ) / 2)‖ = 1 := by
  have heq : I * (T : ℂ) / 2 = ((T / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_half_it (T : ℝ) :
    ‖Complex.exp (-I * (T : ℂ) / 2)‖ = 1 := by
  have heq : -I * (T : ℂ) / 2 = ((-T / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-! ### Spectral Prefactor `(1 + δ)` Gauge Shift for Non-Degenerate `3`-Jet -/

/-- Scalar rogue-wave `3`-jet multiplied by the non-degenerate spectral prefactor `1 + δ`
(analogous to the spectral normalization factor in Equation (30)), preserving `IsManakovLaxJetAt`
while preventing the `m = 2` origin derivative from vanishing at `c₁ = d₁ = c₂ = d₂ = 0`. -/
@[expose] noncomputable def scalarRogueJet3 (c1 d1 c2 d2 : ℝ) :
    ℕ → ℝ → ℝ → ℂ × ℂ
  | 0, X, T => scalarRogueJet c1 d1 c2 d2 0 X T
  | m + 1, X, T =>
    scalarRogueJet c1 d1 c2 d2 (m + 1) X T + scalarRogueJet c1 d1 c2 d2 m X T

private lemma polarizeJet_unit_add (φ ψ : ℕ → ℝ → ℝ → ℂ × ℂ) (m : ℕ) (X T : ℝ) :
    polarizeJet 1 0 (fun k Y S ↦ φ k Y S + ψ k Y S) m X T =
      polarizeJet 1 0 φ m X T + polarizeJet 1 0 ψ m X T := by
  ext i
  fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq]

private lemma polarizeJet_scalarRogueJet3_succ (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) :
    polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) (m + 1) X T =
      polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) (m + 1) X T +
        polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m X T := by
  have hfn :
      polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) (m + 1) X T =
        polarizeJet 1 0
          (fun k Y S ↦ scalarRogueJet c1 d1 c2 d2 (k + 1) Y S +
            scalarRogueJet c1 d1 c2 d2 k Y S) m X T := by
    ext i
    fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3]
  rw [hfn, polarizeJet_unit_add]
  ext i
  fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq]

/-- The `(1 + δ)`-scaled polarized `3`-jet `polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2)` also
satisfies `IsManakovLaxJetAt` at `(unitPlaneWaveU, 0)` and `λ₁ = (2/3)i`. -/
theorem isManakovLaxJetAt_scalarRogueJet3 (c1 d1 c2 d2 : ℝ) (X T : ℝ) :
    IsManakovLaxJetAt unitPlaneWaveU 0 ((2 / 3 : ℂ) * I)
      (polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2)) 3 X T := by
  have hbase := isManakovLaxJetAt_scalarRogueJet c1 d1 c2 d2 X T
  rw [isManakovLaxJetAt_iff] at hbase ⊢
  intro m hm
  cases m with
  | zero =>
    have h0 :
        polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) 0 =
          polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) 0 := by
      funext Y S
      ext i
      fin_cases i <;> simp [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3]
    simpa [h0] using hbase 0 hm
  | succ m =>
    have h1 := hbase (m + 1) hm
    have h2 := hbase m (Nat.lt_of_succ_lt hm)
    rcases h1 with ⟨h1x, h1t⟩
    rcases h2 with ⟨h2x, h2t⟩
    constructor
    · intro i
      have hsum := (h1x i).add (h2x i)
      have hfn :
          (fun y ↦ polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) (m + 1) y T i) =
            fun y ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) (m + 1) y T i +
              polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m y T i := by
        funext y; exact congrFun (polarizeJet_scalarRogueJet3_succ c1 d1 c2 d2 m y T) i
      rw [hfn]
      refine hsum.congr_deriv ?_
      rw [polarizeJet_scalarRogueJet3_succ]
      cases m with
      | zero =>
        have h0eq :
            polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) 0 X T =
              polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) 0 X T := by
          ext j
          fin_cases j <;> simp [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3]
        split_ifs <;> try omega
        simp only [Nat.add_sub_cancel, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, h0eq]
        ring
      | succ m' =>
        split_ifs <;> try omega
        simp only [Nat.add_sub_cancel, Matrix.mulVec_add, Pi.add_apply]
        rw [polarizeJet_scalarRogueJet3_succ]
        simp only [Matrix.mulVec_add, Pi.add_apply]
        ring
    · intro i
      have hsum := (h1t i).add (h2t i)
      have hfn :
          (fun s ↦ polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) (m + 1) X s i) =
            fun s ↦ polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) (m + 1) X s i +
              polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) m X s i := by
        funext s; exact congrFun (polarizeJet_scalarRogueJet3_succ c1 d1 c2 d2 m X s) i
      rw [hfn]
      refine hsum.congr_deriv ?_
      rw [polarizeJet_scalarRogueJet3_succ]
      rcases m with _ | _ | m''
      · have h0eq :
            polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) 0 X T =
              polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) 0 X T := by
          ext j
          fin_cases j <;> simp [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3]
        split_ifs <;> try omega
        simp only [Nat.add_sub_cancel, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, h0eq]
        ring
      · have h0eq :
            polarizeJet 1 0 (scalarRogueJet3 c1 d1 c2 d2) 0 X T =
              polarizeJet 1 0 (scalarRogueJet c1 d1 c2 d2) 0 X T := by
          ext j
          fin_cases j <;> simp [polarizeJet_eq, polarizeVec_eq, scalarRogueJet3]
        split_ifs <;> try omega
        simp only [Nat.add_sub_cancel, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]
        rw [polarizeJet_scalarRogueJet3_succ, h0eq]
        simp only [Matrix.mulVec_add, Pi.add_apply]
        ring
      · have hle1a : 1 ≤ m'' + 2 + 1 := by omega
        have hle1b : 1 ≤ m'' + 2 := by omega
        have hle2a : 2 ≤ m'' + 2 + 1 := by omega
        have hle2b : 2 ≤ m'' + 2 := by omega
        have hsub2a : m'' + 2 + 1 - 2 = m'' + 1 := by omega
        have hsub2b : m'' + 2 - 2 = m'' := by omega
        simp only [hle1a, hle1b, hle2a, hle2b, ↓reduceIte, Nat.add_sub_cancel, hsub2a, hsub2b,
          Matrix.mulVec_add, Pi.add_apply]
        rw [polarizeJet_scalarRogueJet3_succ, polarizeJet_scalarRogueJet3_succ]
        simp only [Matrix.mulVec_add, Pi.add_apply]
        ring

/-! ### First-Order Rogue Wave (`N = 1`, Peregrine Soliton) -/

/-- Unit-amplitude scalar Peregrine rogue wave
`U₁(X, T) = exp(iT) (-1 + 4 (1 + 2iT) / (1 + 4X² + 4T²))`. -/
@[expose] noncomputable def scalarRogueWave1 (X T : ℝ) : ℂ :=
  Complex.exp (I * (T : ℂ)) *
    (-1 + 4 * (1 + 2 * I * (T : ℂ)) / ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ))

/-- First component `u[1](x, t)` of the vector first-order rogue wave solution. -/
@[expose] noncomputable def rogueWaveU1 (a b x t : ℝ) : ℂ :=
  polarizeFieldU a b scalarRogueWave1 x t

/-- Second component `v[1](x, t)` of the vector first-order rogue wave solution. -/
@[expose] noncomputable def rogueWaveV1 (a b x t : ℝ) : ℂ :=
  polarizeFieldV a b scalarRogueWave1 x t

private lemma scalarIteratedDarboux_zero_jet0_ne_zero (c1 d1 c2 d2 X T : ℝ) :
    let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 0).2 0 X T
    ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
  intro φ0
  dsimp only [φ0]
  rw [scalarIteratedDarboux_zero_eq]
  dsimp only [scalarRogueJet3]
  rw [scalarRogueJet_eq, scalarRoguePoly_zero]
  dsimp only
  have hexp_ne : Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) ≠ 0 := Complex.exp_ne_zero _
  have hep_ne : Complex.exp (I * (T : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  by_cases hp : (2 * (X : ℂ) + 2 * I * (T : ℂ) + 1) = 0
  · have hm_ne : (2 * (X : ℂ) + 2 * I * (T : ℂ) - 1) ≠ 0 := by
      intro hm0
      have h2 : (2 : ℂ) = 0 := by linear_combination hp - hm0
      norm_num at h2
    have hpos : 0 < ‖(3 / (2 * I)) ^ 0 * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
        (2 * (X : ℂ) + 2 * I * (T : ℂ) - 1) * Complex.exp (-I * (T : ℂ) / 2)‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      simp [hexp_ne, hm_ne]
    nlinarith [sq_nonneg ‖(3 / (2 * I)) ^ 0 * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
      (2 * (X : ℂ) + 2 * I * (T : ℂ) + 1) * Complex.exp (I * (T : ℂ) / 2)‖]
  · have hpos : 0 < ‖(3 / (2 * I)) ^ 0 * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
        (2 * (X : ℂ) + 2 * I * (T : ℂ) + 1) * Complex.exp (I * (T : ℂ) / 2)‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      simp [hexp_ne, hp, hep_ne]
    nlinarith [sq_nonneg ‖(3 / (2 * I)) ^ 0 * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
      (2 * (X : ℂ) + 2 * I * (T : ℂ) - 1) * Complex.exp (-I * (T : ℂ) / 2)‖]

/-- Step `1` of `scalarIteratedDarboux` on `unitPlaneWaveU` produces `scalarRogueWave1`. -/
theorem scalarRogueWave1_eq_darboux (c1 d1 c2 d2 : ℝ) :
    (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 1).1 = scalarRogueWave1 := by
  funext X T
  rw [scalarIteratedDarboux_succ_eq, scalarIteratedDarboux_zero_eq]
  dsimp only
  rw [scalarDarbouxField_eq, scalarRogueJet3.eq_1, scalarRogueJet_eq, scalarRoguePoly_zero]
  let ex : ℂ := Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
  let ep : ℂ := Complex.exp (I * (T : ℂ) / 2)
  let em : ℂ := Complex.exp (-I * (T : ℂ) / 2)
  let p0 : ℂ := 2 * (X : ℂ) + 2 * I * (T : ℂ) + 1
  let m0 : ℂ := 2 * (X : ℂ) + 2 * I * (T : ℂ) - 1
  have hex_norm : ‖ex‖ ^ 2 = Real.exp (2 * X / 3) := norm_exp_scale_sq X T
  have hep_norm : ‖ep‖ = 1 := norm_exp_half_it T
  have hem_norm : ‖em‖ = 1 := norm_exp_neg_half_it T
  have hp0_norm : ‖p0‖ ^ 2 = (2 * X + 1) ^ 2 + (2 * T) ^ 2 := by
    have hre : p0.re = 2 * X + 1 := by simp [p0]
    have him : p0.im = 2 * T := by simp [p0]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hm0_norm : ‖m0‖ ^ 2 = (2 * X - 1) ^ 2 + (2 * T) ^ 2 := by
    have hre : m0.re = 2 * X - 1 := by simp [m0]
    have him : m0.im = 2 * T := by simp [m0]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hdenom :
      ((‖(1 : ℂ) ^ 0 * ex * p0 * ep‖ ^ 2 + ‖(1 : ℂ) ^ 0 * ex * m0 * em‖ ^ 2 : ℝ) : ℂ) =
        (Real.exp (2 * X / 3) : ℂ) * (2 * ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)) := by
    simp only [pow_zero, one_mul, norm_mul, hex_norm, hep_norm, hem_norm, mul_one, mul_pow,
      hp0_norm, hm0_norm]
    push_cast
    ring
  have hex_mul : ex * (starRingEnd ℂ) ex = (Real.exp (2 * X / 3) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hex_norm]
  have hep_mul : ep * (starRingEnd ℂ) em = Complex.exp (I * (T : ℂ)) := by
    dsimp [ep, em]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hexp_ne : (Real.exp (2 * X / 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hD_ne : ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    nlinarith [sq_nonneg X, sq_nonneg T]
  dsimp only [p0, m0] at hdenom
  simp only [pow_zero, one_mul] at hdenom ⊢
  rw [hdenom, unitPlaneWaveU_eq]
  dsimp only [scalarRogueWave1]
  have hreord :
      3 * I * ((2 / 3 : ℂ) * I - star ((2 / 3 : ℂ) * I)) * (ex * p0 * ep) *
          star (ex * m0 * em) =
        3 * I * ((2 / 3 : ℂ) * I - star ((2 / 3 : ℂ) * I)) *
          (ex * (starRingEnd ℂ) ex) * (ep * (starRingEnd ℂ) em) * p0 * (starRingEnd ℂ) m0 := by
    simp only [star_mul, Complex.star_def]
    ring
  rw [hreord, hex_mul, hep_mul]
  simp only [star_mul, Complex.star_def, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofNat,
    map_add, map_sub, map_one, Complex.conj_ofReal, p0, m0]
  push_cast
  have hD_c : (1 + (X : ℂ) ^ 2 * 4 + (T : ℂ) ^ 2 * 4) ≠ 0 := by
    convert hD_ne using 1; push_cast; ring
  field_simp [hexp_ne, hD_c]
  have hI3 : (I : ℂ) ^ 3 = -I := by linear_combination I * I_sq
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    calc
      (I : ℂ) ^ 4 = ((I : ℂ) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [I_sq]
      _ = 1 := by norm_num
  ring_nf
  simp only [I_sq, hI3, hI4]
  ring

/-- For `(a, b) ≠ (0, 0)`, step `1` of `iteratedGeneralizedDarboux` on the plane-wave seed equals
`(rogueWaveU1 a b, rogueWaveV1 a b)`. -/
theorem rogueWave1_eq_iteratedGeneralizedDarboux {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    let st1 := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) 1
    st1.1 = rogueWaveU1 a b ∧ st1.2.1 = rogueWaveV1 a b := by
  intro s lam1 st1
  have hnondeg (X T : ℝ) (j : ℕ) (hj : j < 1) :
      let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
        (scalarRogueJet3 c1 d1 c2 d2) j).2 0 X T
      ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
    rcases j with _ | j
    · exact scalarIteratedDarboux_zero_jet0_ne_zero c1 d1 c2 d2 X T
    · omega
  constructor
  · funext x t
    have hpol := iteratedGeneralizedDarboux_polarize hbeta ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 1 x t (hnondeg _ _)
    rw [hpol.1, scalarRogueWave1_eq_darboux]
    rfl
  · funext x t
    have hpol := iteratedGeneralizedDarboux_polarize hbeta ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 1 x t (hnondeg _ _)
    rw [hpol.2.1, scalarRogueWave1_eq_darboux]
    rfl

private theorem isManakovSolution_scalarRogueWave1 :
    IsManakovSolution scalarRogueWave1 0 := by
  rw [isManakovSolution_iff]
  intro X T
  let ep : ℝ → ℂ := fun S ↦ Complex.exp (I * (S : ℂ))
  let D : ℝ → ℝ → ℂ := fun Y S ↦ ((1 + 4 * Y ^ 2 + 4 * S ^ 2 : ℝ) : ℂ)
  let N : ℝ → ℂ := fun S ↦ 4 * (1 + 2 * I * (S : ℂ))
  let F : ℝ → ℝ → ℂ := fun Y S ↦ -1 + N S / D Y S
  have hY : HasDerivAt (fun Y : ℝ ↦ (Y : ℂ)) 1 X := Complex.ofRealCLM.hasDerivAt
  have hS : HasDerivAt (fun S : ℝ ↦ (S : ℂ)) 1 T := Complex.ofRealCLM.hasDerivAt
  have hep_T : HasDerivAt ep (I * ep T) T := by
    have hlin : HasDerivAt (fun S : ℝ ↦ I * (S : ℂ)) (I * 1) T := hS.const_mul I
    have hcomp := (Complex.hasDerivAt_exp (I * (T : ℂ))).comp T hlin
    refine hcomp.congr_deriv ?_
    simp [ep]; ring
  have hD_ne (Y S : ℝ) : D Y S ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    nlinarith [sq_nonneg Y, sq_nonneg S]
  have hDX (Y S : ℝ) : HasDerivAt (fun Z : ℝ ↦ D Z S) (8 * (Y : ℂ)) Y := by
    have hZ : HasDerivAt (fun Z : ℝ ↦ (Z : ℂ)) 1 Y := Complex.ofRealCLM.hasDerivAt
    have hfn : (fun Z : ℝ ↦ D Z S) =
        fun Z : ℝ ↦ 1 + 4 * (Z : ℂ) ^ 2 + 4 * (S : ℂ) ^ 2 := by
      funext Z; dsimp [D]; push_cast; ring
    rw [hfn]
    have hd := (((hZ.pow 2).const_mul (4 : ℂ)).const_add (1 : ℂ)).add_const (4 * (S : ℂ) ^ 2)
    refine hd.congr_deriv ?_
    ring
  have hDT : HasDerivAt (fun S : ℝ ↦ D X S) (8 * (T : ℂ)) T := by
    have hfn : (fun S : ℝ ↦ D X S) =
        fun S : ℝ ↦ 1 + 4 * (X : ℂ) ^ 2 + 4 * (S : ℂ) ^ 2 := by
      funext S; dsimp [D]; push_cast; ring
    rw [hfn]
    have hd := ((hS.pow 2).const_mul (4 : ℂ)).const_add (1 + 4 * (X : ℂ) ^ 2)
    refine hd.congr_deriv ?_
    ring
  have hNT : HasDerivAt N (8 * I) T := by
    have hd := ((hS.const_mul (2 * I)).const_add (1 : ℂ)).const_mul (4 : ℂ)
    refine hd.congr_deriv ?_
    ring
  have hFX (Y S : ℝ) :
      HasDerivAt (fun Z : ℝ ↦ F Z S) (-N S * (8 * (Y : ℂ)) / D Y S ^ 2) Y := by
    have hd := ((hasDerivAt_const Y (N S)).div (hDX Y S) (hD_ne Y S)).const_add (-1 : ℂ)
    refine hd.congr_deriv ?_
    ring
  have hFT :
      HasDerivAt (fun S : ℝ ↦ F X S)
        ((8 * I * D X T - N T * (8 * (T : ℂ))) / D X T ^ 2) T := by
    exact (hNT.div hDT (hD_ne X T)).const_add (-1 : ℂ)
  have hpx_eq :
      partialX scalarRogueWave1 =
        fun Y S : ℝ ↦ ep S * (-N S * (8 * (Y : ℂ)) / D Y S ^ 2) := by
    funext Y S
    have hfn : (fun Z : ℝ ↦ scalarRogueWave1 Z S) = fun Z : ℝ ↦ ep S * F Z S := rfl
    rw [partialX_def, hfn, ((hFX Y S).const_mul (ep S)).deriv]
  have hFXX :
      HasDerivAt (fun Y : ℝ ↦ -N T * (8 * (Y : ℂ)) / D Y T ^ 2)
        ((-N T * 8 * D X T ^ 2 - (-N T * (8 * (X : ℂ))) * (2 * D X T * (8 * (X : ℂ)))) /
          (D X T ^ 2) ^ 2) X := by
    have hnum : HasDerivAt (fun Y : ℝ ↦ -N T * (8 * (Y : ℂ))) (-N T * 8) X := by
      have hd := (hY.const_mul (8 : ℂ)).const_mul (-N T)
      refine hd.congr_deriv ?_; ring
    have hden : HasDerivAt (fun Y : ℝ ↦ D Y T ^ 2) (2 * D X T * (8 * (X : ℂ))) X := by
      have hd := (hDX X T).pow 2
      refine hd.congr_deriv ?_; ring
    exact hnum.div hden (pow_ne_zero 2 (hD_ne X T))
  have hUxx :
      HasDerivAt (fun Y : ℝ ↦ partialX scalarRogueWave1 Y T)
        (ep T *
          ((-N T * 8 * D X T ^ 2 - (-N T * (8 * (X : ℂ))) * (2 * D X T * (8 * (X : ℂ)))) /
            (D X T ^ 2) ^ 2)) X := by
    rw [hpx_eq]
    exact hFXX.const_mul (ep T)
  have hUt :
      HasDerivAt (fun S : ℝ ↦ scalarRogueWave1 X S)
        (I * ep T * F X T +
          ep T * ((8 * I * D X T - N T * (8 * (T : ℂ))) / D X T ^ 2)) T := by
    have hfn : (fun S : ℝ ↦ scalarRogueWave1 X S) = fun S : ℝ ↦ ep S * F X S := rfl
    rw [hfn]
    exact hep_T.mul hFT
  have hexp_norm : ‖ep T‖ = 1 := by
    have heq : I * (T : ℂ) = ((T : ℂ) * I) := by ring
    dsimp [ep]; rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hnorm_U : ((‖scalarRogueWave1 X T‖ ^ 2 : ℝ) : ℂ) = F X T * (starRingEnd ℂ) (F X T) := by
    have hval : scalarRogueWave1 X T = ep T * F X T := rfl
    rw [hval, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [isManakovSolutionAt_iff, isManakovRegularAt_iff, manakovResidualU_def, manakovResidualV_def,
    partialT_def, partialT_def, partialXX_def, partialXX_def]
  refine ⟨⟨((hFX X T).const_mul (ep T)).differentiableAt,
    differentiableAt_const _, hUxx.differentiableAt,
    by simp [partialX_def], hUt.differentiableAt,
    differentiableAt_const _⟩, ?_, ?_⟩
  · rw [hUt.deriv, hUxx.deriv]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [hnorm_U]
    have hUval : scalarRogueWave1 X T = ep T * F X T := rfl
    rw [hUval]
    have hD_c : D X T = 1 + 4 * (X : ℂ) ^ 2 + 4 * (T : ℂ) ^ 2 := by
      dsimp [D]; push_cast; ring
    have hD_star : (starRingEnd ℂ) (D X T) = D X T := by
      dsimp [D]; exact Complex.conj_ofReal _
    have hF_star :
        (starRingEnd ℂ) (F X T) = -1 + 4 * (1 - 2 * I * (T : ℂ)) / D X T := by
      dsimp [F, N]
      simp only [map_add, map_neg, map_one, map_div₀, map_mul, Complex.conj_ofNat,
        Complex.conj_I, Complex.conj_ofReal, hD_star]
      ring
    rw [hF_star]
    dsimp [F, N]
    have hDne := hD_ne X T
    field_simp [hDne]
    rw [hD_c]
    have hI3 : (I : ℂ) ^ 3 = -I := by linear_combination I * I_sq
    ring_nf
    simp only [I_sq, hI3]
    ring
  · simp [partialX_def]

/-- The vector first-order rogue wave `(rogueWaveU1 a b, rogueWaveV1 a b)` is an exact global
solution of the focusing Manakov system for all `a, b : ℝ` (Equation (32) corrected). -/
theorem isManakovSolution_rogueWave1 (a b : ℝ) :
    IsManakovSolution (rogueWaveU1 a b) (rogueWaveV1 a b) :=
  isManakovSolution_polarizeField isManakovSolution_scalarRogueWave1

/-- Crest amplification at the origin `(0, 0)`: the first-order vector rogue wave amplifies the
background plane-wave amplitudes `|a|` and `|b|` by a factor of `3`. -/
theorem norm_rogueWave1_origin (a b : ℝ) :
    ‖rogueWaveU1 a b 0 0‖ = 3 * |a| ∧ ‖rogueWaveV1 a b 0 0‖ = 3 * |b| := by
  have h1 : scalarRogueWave1 0 0 = 3 := by
    simp only [scalarRogueWave1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.ofReal_one, div_one]
    norm_num
  constructor
  · simp only [rogueWaveU1, polarizeFieldU_eq, mul_zero, h1, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_ofNat]
    ring
  · simp only [rogueWaveV1, polarizeFieldV_eq, mul_zero, h1, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_ofNat]
    ring

/-! ### Second-Order Rogue Wave (`N = 2`) -/

/-- Rational-cleared polynomial envelope `(Q₁, R₁)` of the first-step Darboux spinor `J₁[0]`
for the second-order rogue wave. -/
@[expose] noncomputable def scalarSecondJetPoly (c1 d1 : ℝ) (X T : ℝ) : ℂ × ℂ :=
  let W0 : ℂ := (X : ℂ) + I * (T : ℂ)
  let W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
  let wbar : ℂ := 2 * (X : ℂ) - 2 * I * (T : ℂ)
  let D : ℂ := ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)
  let Z : ℂ := (8 / 3 : ℂ) * W0 ^ 3 - 2 * W0 - 4 * W1
  (D * (2 * W0 + 1) + (wbar - 1) * Z, D * (2 * W0 - 1) - (wbar + 1) * Z)

private lemma scalarSecondJetPoly_ne_zero (c1 d1 X T : ℝ) :
    (scalarSecondJetPoly c1 d1 X T).1 ≠ 0 ∨ (scalarSecondJetPoly c1 d1 X T).2 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hQ, hR⟩
  dsimp only [scalarSecondJetPoly] at hQ hR
  set W0 : ℂ := (X : ℂ) + I * (T : ℂ)
  set W1 : ℂ := I * (T : ℂ) + (c1 : ℂ) + I * (d1 : ℂ)
  set wbar : ℂ := 2 * (X : ℂ) - 2 * I * (T : ℂ)
  set D : ℂ := ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)
  set Z : ℂ := (8 / 3 : ℂ) * W0 ^ 3 - 2 * W0 - 4 * W1
  have hZ : Z = 2 * D * W0 := by linear_combination -(hQ + hR) / 2
  have hD0 : D + wbar * Z = 0 := by linear_combination (hQ - hR) / 2
  rw [hZ] at hD0
  have hwW : wbar * W0 = ((2 * (X ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    dsimp [wbar, W0]; push_cast; ring_nf; rw [I_sq]; ring
  have hreal_eq : D + 2 * D * (wbar * W0) = 0 := by linear_combination hD0
  rw [hwW] at hreal_eq
  have hre := congrArg Complex.re hreal_eq
  dsimp [D] at hre
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im] at hre
  nlinarith [sq_nonneg X, sq_nonneg T]

private lemma scalarIteratedDarboux_one_jet0 (c1 d1 c2 d2 X T : ℝ) :
    let scale : ℂ := Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
    let D : ℂ := ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)
    let q := scalarSecondJetPoly c1 d1 X T
    (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 1).2 0 X T =
      (scale * Complex.exp (I * (T : ℂ) / 2) * q.1 / D,
       scale * Complex.exp (-I * (T : ℂ) / 2) * q.2 / D) := by
  intro scale D q
  rw [scalarIteratedDarboux_succ_eq, scalarIteratedDarboux_zero_eq]
  dsimp only
  rw [scalarDarbouxStepJet_eq, scalarRogueJet3.eq_2, scalarRogueJet3.eq_1, scalarDarbouxAtBase_eq]
  have hφ0_eq : scalarRogueJet c1 d1 c2 d2 0 X T =
      (scale * (2 * (X : ℂ) + 2 * I * (T : ℂ) + 1) * Complex.exp (I * (T : ℂ) / 2),
       scale * (2 * (X : ℂ) + 2 * I * (T : ℂ) - 1) * Complex.exp (-I * (T : ℂ) / 2)) := by
    rw [scalarRogueJet_eq, scalarRoguePoly_zero]
    simp [scale]
  have hφ1_eq : scalarRogueJet c1 d1 c2 d2 1 X T =
      ((3 / (2 * I)) * scale * (scalarRoguePoly c1 d1 c2 d2 1 X T).1 *
        Complex.exp (I * (T : ℂ) / 2),
       (3 / (2 * I)) * scale * (scalarRoguePoly c1 d1 c2 d2 1 X T).2 *
        Complex.exp (-I * (T : ℂ) / 2)) := by
    simp [scalarRogueJet_eq, scale]
  rw [hφ0_eq, hφ1_eq]
  let ep : ℂ := Complex.exp (I * (T : ℂ) / 2)
  let em : ℂ := Complex.exp (-I * (T : ℂ) / 2)
  let p0 : ℂ := 2 * (X : ℂ) + 2 * I * (T : ℂ) + 1
  let m0 : ℂ := 2 * (X : ℂ) + 2 * I * (T : ℂ) - 1
  let P1 : ℂ := (scalarRoguePoly c1 d1 c2 d2 1 X T).1
  let M1 : ℂ := (scalarRoguePoly c1 d1 c2 d2 1 X T).2
  have hex_norm : ‖scale‖ ^ 2 = Real.exp (2 * X / 3) := norm_exp_scale_sq X T
  have hep_norm : ‖ep‖ = 1 := norm_exp_half_it T
  have hem_norm : ‖em‖ = 1 := norm_exp_neg_half_it T
  have hp0_norm : ‖p0‖ ^ 2 = (2 * X + 1) ^ 2 + (2 * T) ^ 2 := by
    have hre : p0.re = 2 * X + 1 := by simp [p0]
    have him : p0.im = 2 * T := by simp [p0]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hm0_norm : ‖m0‖ ^ 2 = (2 * X - 1) ^ 2 + (2 * T) ^ 2 := by
    have hre : m0.re = 2 * X - 1 := by simp [m0]
    have him : m0.im = 2 * T := by simp [m0]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hdenom :
      ((‖scale * p0 * ep‖ ^ 2 + ‖scale * m0 * em‖ ^ 2 : ℝ) : ℂ) =
        (Real.exp (2 * X / 3) : ℂ) * (2 * D) := by
    simp only [norm_mul, hex_norm, hep_norm, hem_norm, mul_one, mul_pow, hp0_norm, hm0_norm, D]
    push_cast; ring
  have hex_mul : scale * (starRingEnd ℂ) scale = (Real.exp (2 * X / 3) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hex_norm]
  have hep_star : (starRingEnd ℂ) ep = em := by
    dsimp [ep, em]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  have hem_star : (starRingEnd ℂ) em = ep := by
    dsimp [ep, em]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hep_em : ep * em = 1 := by
    dsimp [ep, em]; rw [← Complex.exp_add]; have : I * (T : ℂ) / 2 + -I * (T : ℂ) / 2 = 0 := by ring
    rw [this, Complex.exp_zero]
  have hexp_ne : (Real.exp (2 * X / 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hD_ne : D ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    nlinarith [sq_nonneg X, sq_nonneg T]
  have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
  rw [hdenom]
  have hp0_norm_c : ((‖p0‖ : ℂ) ^ 2) = p0 * (starRingEnd ℂ) p0 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hm0_norm_c : ((‖m0‖ : ℂ) ^ 2) = m0 * (starRingEnd ℂ) m0 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ext
  · dsimp only
    simp only [norm_mul, star_mul, Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofNat,
      Prod.fst_add, Prod.snd_add, Complex.ofReal_mul]
    have h1 :
        ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
            ((‖scale‖ : ℂ) * (‖m0‖ : ℂ) * (‖em‖ : ℂ)) ^ 2 *
            (3 / (2 * I) * scale * P1 * ep + scale * p0 * ep) -
          ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
            (scale * p0 * ep) *
            ((starRingEnd ℂ) em * ((starRingEnd ℂ) m0 * (starRingEnd ℂ) scale)) *
            (3 / (2 * I) * scale * M1 * em + scale * m0 * em) =
        ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
            (Real.exp (2 * X / 3) : ℂ) * scale * ep * (starRingEnd ℂ) m0 *
            (m0 * (3 / (2 * I) * P1 + p0) - p0 * (3 / (2 * I) * M1 + m0) * (ep * em)) := by
      have hsc_n : ((‖scale‖ : ℂ) ^ 2) = (Real.exp (2 * X / 3) : ℂ) := by
        exact_mod_cast hex_norm
      have hem_n : ((‖em‖ : ℂ)) = 1 := by exact_mod_cast hem_norm
      have hsc : scale * (starRingEnd ℂ) scale = (Real.exp (2 * X / 3) : ℂ) := hex_mul
      calc
        ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              ((‖scale‖ : ℂ) * (‖m0‖ : ℂ) * (‖em‖ : ℂ)) ^ 2 *
              (3 / (2 * I) * scale * P1 * ep + scale * p0 * ep) -
            ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              (scale * p0 * ep) *
              ((starRingEnd ℂ) em * ((starRingEnd ℂ) m0 * (starRingEnd ℂ) scale)) *
              (3 / (2 * I) * scale * M1 * em + scale * m0 * em)
          = ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              (((‖scale‖ : ℂ) ^ 2) * ((‖m0‖ : ℂ) ^ 2) * ((‖em‖ : ℂ)) ^ 2) *
              (3 / (2 * I) * scale * P1 * ep + scale * p0 * ep) -
            ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              (scale * (starRingEnd ℂ) scale) * scale * ep * (starRingEnd ℂ) m0 *
              (p0 * (3 / (2 * I) * M1 + m0) * ((starRingEnd ℂ) em * em)) := by ring
        _ = _ := by rw [hsc_n, hm0_norm_c, hem_n, hsc, hem_star]; ring
    rw [h1, hep_em]
    field_simp [hexp_ne, hD_ne, hI_ne]
    simp only [q, D, scalarSecondJetPoly, P1, M1, p0, m0, scalarRoguePoly_one_eq, map_add,
      map_sub, map_mul, map_one, Complex.conj_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hI3 : (I : ℂ) ^ 3 = -I := by linear_combination I * I_sq
    have hI4 : (I : ℂ) ^ 4 = 1 := by
      calc
        (I : ℂ) ^ 4 = ((I : ℂ) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [I_sq]
        _ = 1 := by norm_num
    ring_nf
    simp only [I_sq, hI3, hI4]
    dsimp only [ep]
    ring_nf
  · dsimp only
    simp only [norm_mul, star_mul, Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofNat,
      Prod.fst_add, Prod.snd_add, Complex.ofReal_mul]
    have h1 :
        -(((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D))) *
            (scale * m0 * em) *
            ((starRingEnd ℂ) ep * ((starRingEnd ℂ) p0 * (starRingEnd ℂ) scale)) *
            (3 / (2 * I) * scale * P1 * ep + scale * p0 * ep) +
          ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
            ((‖scale‖ : ℂ) * (‖p0‖ : ℂ) * (‖ep‖ : ℂ)) ^ 2 *
            (3 / (2 * I) * scale * M1 * em + scale * m0 * em) =
        ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
            ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
            (Real.exp (2 * X / 3) : ℂ) * scale * em * (starRingEnd ℂ) p0 *
            (p0 * (3 / (2 * I) * M1 + m0) - m0 * (3 / (2 * I) * P1 + p0) * (ep * em)) := by
      have hsc_n : ((‖scale‖ : ℂ) ^ 2) = (Real.exp (2 * X / 3) : ℂ) := by
        exact_mod_cast hex_norm
      have hep_n : ((‖ep‖ : ℂ)) = 1 := by exact_mod_cast hep_norm
      have hsc : scale * (starRingEnd ℂ) scale = (Real.exp (2 * X / 3) : ℂ) := hex_mul
      calc
        -(((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D))) *
              (scale * m0 * em) *
              ((starRingEnd ℂ) ep * ((starRingEnd ℂ) p0 * (starRingEnd ℂ) scale)) *
              (3 / (2 * I) * scale * P1 * ep + scale * p0 * ep) +
            ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              ((‖scale‖ : ℂ) * (‖p0‖ : ℂ) * (‖ep‖ : ℂ)) ^ 2 *
              (3 / (2 * I) * scale * M1 * em + scale * m0 * em)
          = ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              (((‖scale‖ : ℂ) ^ 2) * ((‖p0‖ : ℂ) ^ 2) * ((‖ep‖ : ℂ)) ^ 2) *
              (3 / (2 * I) * scale * M1 * em + scale * m0 * em) -
            ((2 / 3 : ℂ) * I - -I * (2 / 3)) /
              ((Real.exp (2 * X / 3) : ℂ) * (2 * D)) *
              (scale * (starRingEnd ℂ) scale) * scale * em * (starRingEnd ℂ) p0 *
              (m0 * (3 / (2 * I) * P1 + p0) * ((starRingEnd ℂ) ep * ep)) := by ring
        _ = _ := by rw [hsc_n, hp0_norm_c, hep_n, hsc, hep_star]; ring
    rw [h1, hep_em]
    field_simp [hexp_ne, hD_ne, hI_ne]
    simp only [q, D, scalarSecondJetPoly, P1, M1, p0, m0, scalarRoguePoly_one_eq, map_add,
      map_mul, map_one, Complex.conj_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hI3 : (I : ℂ) ^ 3 = -I := by linear_combination I * I_sq
    have hI4 : (I : ℂ) ^ 4 = 1 := by
      calc
        (I : ℂ) ^ 4 = ((I : ℂ) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [I_sq]
        _ = 1 := by norm_num
    ring_nf
    simp only [I_sq, hI3, hI4]
    dsimp only [em]
    ring_nf

/-- The first-step Darboux spinor `J₁[0](X, T)` is nonvanishing for all `(X, T) ∈ ℝ²` and all
shift parameters `(c₁, d₁, c₂, d₂)`. -/
theorem scalarIteratedDarboux_one_jet0_ne_zero (c1 d1 c2 d2 X T : ℝ) :
    let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 1).2 0 X T
    ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
  intro φ0
  rw [show φ0 = _ from scalarIteratedDarboux_one_jet0 c1 d1 c2 d2 X T]
  dsimp only
  have hexp_ne : Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) ≠ 0 := Complex.exp_ne_zero _
  have hep_ne : Complex.exp (I * (T : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hem_ne : Complex.exp (-I * (T : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hD_ne : ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    nlinarith [sq_nonneg X, sq_nonneg T]
  rcases scalarSecondJetPoly_ne_zero c1 d1 X T with h1 | h2
  · have hpos : 0 < ‖Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
        Complex.exp (I * (T : ℂ) / 2) * (scalarSecondJetPoly c1 d1 X T).1 /
        ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hexp_ne hep_ne) h1) hD_ne
    nlinarith [sq_nonneg ‖Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
      Complex.exp (-I * (T : ℂ) / 2) * (scalarSecondJetPoly c1 d1 X T).2 /
      ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)‖]
  · have hpos : 0 < ‖Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
        Complex.exp (-I * (T : ℂ) / 2) * (scalarSecondJetPoly c1 d1 X T).2 /
        ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hexp_ne hem_ne) h2) hD_ne
    nlinarith [sq_nonneg ‖Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3) *
      Complex.exp (I * (T : ℂ) / 2) * (scalarSecondJetPoly c1 d1 X T).1 /
      ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)‖]

/-- Unit-amplitude scalar second-order rogue wave `U₂(X, T)` with free shift parameters
`(c₁, d₁)`. -/
@[expose] noncomputable def scalarRogueWave2 (c1 d1 : ℝ) (X T : ℝ) : ℂ :=
  let q := scalarSecondJetPoly c1 d1 X T
  let denom : ℂ := ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ)
  scalarRogueWave1 X T - 4 * Complex.exp (I * (T : ℂ)) * q.1 * star q.2 / denom

/-- First component `u[2](x, t)` of the vector second-order rogue wave solution. -/
@[expose] noncomputable def rogueWaveU2 (a b c1 d1 x t : ℝ) : ℂ :=
  polarizeFieldU a b (scalarRogueWave2 c1 d1) x t

/-- Second component `v[2](x, t)` of the vector second-order rogue wave solution. -/
@[expose] noncomputable def rogueWaveV2 (a b c1 d1 x t : ℝ) : ℂ :=
  polarizeFieldV a b (scalarRogueWave2 c1 d1) x t

/-- Step `2` of `scalarIteratedDarboux` on `unitPlaneWaveU` produces `scalarRogueWave2 c1 d1`. -/
theorem scalarRogueWave2_eq_darboux (c1 d1 c2 d2 : ℝ) :
    (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 2).1 = scalarRogueWave2 c1 d1 := by
  funext X T
  have hU1 :
      (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
        (scalarRogueJet3 c1 d1 c2 d2) 1).1 = scalarRogueWave1 :=
    scalarRogueWave1_eq_darboux c1 d1 c2 d2
  have hJ1 := scalarIteratedDarboux_one_jet0 c1 d1 c2 d2 X T
  dsimp only at hJ1
  have hstep :
      (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
        (scalarRogueJet3 c1 d1 c2 d2) 2).1 X T =
        scalarDarbouxField
          (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
            (scalarRogueJet3 c1 d1 c2 d2) 1).1
          ((2 / 3 : ℂ) * I)
          ((scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
            (scalarRogueJet3 c1 d1 c2 d2) 1).2 0) X T := rfl
  rw [hstep, hU1, scalarDarbouxField_eq, hJ1]
  dsimp only [scalarRogueWave2]
  let scale : ℂ := Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
  let ep : ℂ := Complex.exp (I * (T : ℂ) / 2)
  let em : ℂ := Complex.exp (-I * (T : ℂ) / 2)
  let D : ℝ := 1 + 4 * X ^ 2 + 4 * T ^ 2
  let q := scalarSecondJetPoly c1 d1 X T
  have hex_norm : ‖scale‖ ^ 2 = Real.exp (2 * X / 3) := norm_exp_scale_sq X T
  have hep_norm : ‖ep‖ = 1 := norm_exp_half_it T
  have hem_norm : ‖em‖ = 1 := norm_exp_neg_half_it T
  have hD_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg X, sq_nonneg T]
  have hD_abs : |D| = D := abs_of_pos hD_pos
  have hex_mul : scale * (starRingEnd ℂ) scale = (Real.exp (2 * X / 3) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hex_norm]
  have hep_mul : ep * (starRingEnd ℂ) em = Complex.exp (I * (T : ℂ)) := by
    dsimp [ep, em]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hdenom :
      ((‖scale * ep * q.1 / (D : ℂ)‖ ^ 2 + ‖scale * em * q.2 / (D : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (Real.exp (2 * X / 3) : ℂ) * ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 2 := by
    simp only [norm_div, norm_mul, hex_norm, hep_norm, hem_norm, mul_one, mul_pow, div_pow,
      Complex.norm_real, Real.norm_eq_abs, hD_abs]
    push_cast
    ring
  have hexp_ne : (Real.exp (2 * X / 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hq_ne : ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    rcases scalarSecondJetPoly_ne_zero c1 d1 X T with h1 | h2
    · have : 0 < ‖q.1‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr h1)
      nlinarith [sq_nonneg ‖q.2‖]
    · have : 0 < ‖q.2‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr h2)
      nlinarith [sq_nonneg ‖q.1‖]
  rw [hdenom]
  simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofNat]
  have hreord :
      scalarRogueWave1 X T +
          3 * I * ((2 / 3 : ℂ) * I - -I * (2 / 3)) * (scale * ep * q.1 / (D : ℂ)) *
              ((starRingEnd ℂ) q.2 * ((starRingEnd ℂ) em * (starRingEnd ℂ) scale) / (D : ℂ)) /
            ((Real.exp (2 * X / 3) : ℂ) * ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 2) =
        scalarRogueWave1 X T +
          3 * I * ((2 / 3 : ℂ) * I - -I * (2 / 3)) *
            (scale * (starRingEnd ℂ) scale) * (ep * (starRingEnd ℂ) em) * q.1 *
            (starRingEnd ℂ) q.2 / (D : ℂ) ^ 2 /
            ((Real.exp (2 * X / 3) : ℂ) * ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 2) := by
    ring
  rw [hreord, hex_mul, hep_mul]
  dsimp only [q]
  field_simp [hexp_ne, hD_ne, hq_ne]
  ring_nf
  rw [I_sq]
  ring

/-- For `(a, b) ≠ (0, 0)`, step `2` of `iteratedGeneralizedDarboux` on the plane-wave seed equals
`(rogueWaveU2 a b c1 d1, rogueWaveV2 a b c1 d1)`. -/
theorem rogueWave2_eq_iteratedGeneralizedDarboux {a b : ℝ} (hbeta : a ^ 2 + b ^ 2 ≠ 0)
    (c1 d1 c2 d2 : ℝ) :
    let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let lam1 : ℂ := (s : ℂ) * ((2 / 3 : ℂ) * I)
    let st2 := iteratedGeneralizedDarboux (planeWaveU a b) (planeWaveV a b) lam1
      (polarizeJet a b (scalarRogueJet3 c1 d1 c2 d2)) 2
    st2.1 = rogueWaveU2 a b c1 d1 ∧ st2.2.1 = rogueWaveV2 a b c1 d1 := by
  intro s lam1 st2
  have hnondeg (X T : ℝ) (j : ℕ) (hj : j < 2) :
      let φ0 := (scalarIteratedDarboux unitPlaneWaveU ((2 / 3 : ℂ) * I)
        (scalarRogueJet3 c1 d1 c2 d2) j).2 0 X T
      ‖φ0.1‖ ^ 2 + ‖φ0.2‖ ^ 2 ≠ 0 := by
    rcases j with _ | _ | j
    · exact scalarIteratedDarboux_zero_jet0_ne_zero c1 d1 c2 d2 X T
    · exact scalarIteratedDarboux_one_jet0_ne_zero c1 d1 c2 d2 X T
    · omega
  constructor
  · funext x t
    have hpol := iteratedGeneralizedDarboux_polarize hbeta ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 2 x t (hnondeg _ _)
    rw [hpol.1, scalarRogueWave2_eq_darboux c1 d1 c2 d2]
    rfl
  · funext x t
    have hpol := iteratedGeneralizedDarboux_polarize hbeta ((2 / 3 : ℂ) * I)
      (scalarRogueJet3 c1 d1 c2 d2) 2 x t (hnondeg _ _)
    rw [hpol.2.1, scalarRogueWave2_eq_darboux c1 d1 c2 d2]
    rfl

/-- Crest amplification at the origin `(0, 0)` with zero shift parameters `c₁ = d₁ = 0`: the
second-order vector rogue wave amplifies the background plane-wave amplitudes `|a|` and `|b|` by
a factor of `5`. -/
theorem norm_rogueWave2_origin (a b : ℝ) :
    ‖rogueWaveU2 a b 0 0 0 0‖ = 5 * |a| ∧ ‖rogueWaveV2 a b 0 0 0 0‖ = 5 * |b| := by
  have hq : scalarSecondJetPoly 0 0 0 0 = (1, -1) := by
    simp only [scalarSecondJetPoly, Complex.ofReal_zero, mul_zero, add_zero, sub_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Complex.ofReal_one, one_mul, zero_add]
    ext <;> norm_num
  have h1 : scalarRogueWave1 0 0 = 3 := by
    simp only [scalarRogueWave1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.ofReal_one, div_one]
    norm_num
  have h2 : scalarRogueWave2 0 0 0 0 = 5 := by
    dsimp only [scalarRogueWave2]
    rw [hq, h1]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_neg, star_one,
      norm_one, norm_neg, one_pow]
    norm_num
  constructor
  · simp only [rogueWaveU2, polarizeFieldU_eq, mul_zero, h2, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_ofNat]
    ring
  · simp only [rogueWaveV2, polarizeFieldV_eq, mul_zero, h2, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_ofNat]
    ring

end Papers.arxiv_1605_06132
