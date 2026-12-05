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
# Counterexamples to Source Manuscript Typographical Discrepancies

Formal counterexamples verifying three mathematical discrepancies in `PRE.tex`
(`arXiv:1605.06132v1`) under the paper's standing assumptions; see `README.md`
(`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_1605_06132.erratum_printed_prefactor_2i_fails_covariance`
- `Papers.arxiv_1605_06132.erratum_eq32_not_manakov_solution`
- `Papers.arxiv_1605_06132.erratum_appendix_R10_not_lax_solution`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (6)–(7), (10)–(11), (15)–(16), (19)–(20),
  (23)–(24), (27)–(28)), Section 3 (Equation (32)), and Section 6 (Appendix).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

private lemma planeWaveU_eq (a b x t : ℝ) :
    planeWaveU a b x t =
      (a : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

private lemma planeWaveV_eq (a b x t : ℝ) :
    planeWaveV a b x t =
      (b : ℂ) * Complex.exp (I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

private lemma unitPlaneWaveU_eq (X T : ℝ) :
    unitPlaneWaveU X T = Complex.exp (I * (T : ℂ)) := rfl

private lemma polarizeJet_eq (a b : ℝ) (φ : ℕ → ℝ → ℝ → ℂ × ℂ) (m : ℕ) (x t : ℝ) :
    polarizeJet a b φ m x t =
      let s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let beta : ℝ := a ^ 2 + b ^ 2
      polarizeVec a b (((s : ℂ)⁻¹ ^ m) • φ m (s * x) (beta * t)) := rfl

private lemma polarizeVec_eq (a b : ℝ) (v : ℂ × ℂ) :
    polarizeVec a b v =
      let s : ℂ := (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)
      ![v.1, ((a : ℂ) / s) * v.2, ((b : ℂ) / s) * v.2] := rfl

private lemma scalarRogueJet3_zero_eq (c1 d1 c2 d2 : ℝ) (X T : ℝ) :
    scalarRogueJet3 c1 d1 c2 d2 0 X T = scalarRogueJet c1 d1 c2 d2 0 X T := rfl

private lemma scalarRogueJet_eq (c1 d1 c2 d2 : ℝ) (m : ℕ) (X T : ℝ) :
    scalarRogueJet c1 d1 c2 d2 m X T =
      let scale : ℂ := ((3 / (2 * I)) ^ m) * Complex.exp (((X : ℂ) + I * (T : ℂ)) / 3)
      let p := scalarRoguePoly c1 d1 c2 d2 m X T
      (scale * p.1 * Complex.exp (I * (T : ℂ) / 2),
       scale * p.2 * Complex.exp (-I * (T : ℂ) / 2)) := rfl

/-- Counterexample to the printed `+ 2 i (λ - λ*)` potential-update prefactor in Section 2
(Equations (6)–(7), (10)–(11), (15)–(16), (19)–(20), (23)–(24), and (27)–(28)) of `PRE.tex`:
on the unit plane-wave seed `(u₀, v₀) = (planeWaveU 1 0, planeWaveV 1 0)` at spectral parameter
`λ₁ = (2/3) i` and genuine nonzero global Lax eigenfunction
`R₁ = polarizeJet 1 0 (scalarRogueJet3 0 0 0 0) 0`, replacing `3 i` (`darbouxStepU`) by `2 i`
violates the spatial Darboux covariance identity `(T₁)_x + T₁ U(0) - Ũ(0) T₁ = 0` at
`(x, t) = (0, 0)`. -/
theorem erratum_printed_prefactor_2i_fails_covariance :
    let u0 := planeWaveU 1 0
    let v0 := planeWaveV 1 0
    let lam1 : ℂ := (2 / 3 : ℂ) * I
    let R1 : ℝ → ℝ → Fin 3 → ℂ := polarizeJet 1 0 (scalarRogueJet3 0 0 0 0) 0
    let u_printed (x t : ℝ) : ℂ :=
      u0 x t + 2 * I * (lam1 - star lam1) * R1 x t 0 * star (R1 x t 1) / vecNormSq (R1 x t)
    let v_printed (x t : ℝ) : ℂ :=
      v0 x t + 2 * I * (lam1 - star lam1) * R1 x t 0 * star (R1 x t 2) / vecNormSq (R1 x t)
    IsManakovLaxSolution u0 v0 lam1 R1 ∧
      (∀ x t : ℝ, R1 x t ≠ 0) ∧
      Matrix.entrywiseDeriv (fun y ↦ darbouxMatrix (R1 y 0) lam1 0) 0 +
        darbouxMatrix (R1 0 0) lam1 0 * laxU u0 v0 0 0 0 -
        laxU u_printed v_printed 0 0 0 * darbouxMatrix (R1 0 0) lam1 0 ≠ 0 := by
  intro u0 v0 lam1 R1 u_printed v_printed
  have hu0 : u0 = unitPlaneWaveU := by
    funext x t
    simp [u0, planeWaveU_eq, unitPlaneWaveU_eq]
  have hv0 : v0 = 0 := by
    funext x t
    simp [v0, planeWaveV_eq]
  have hlax : IsManakovLaxSolution u0 v0 lam1 R1 := by
    rw [isManakovLaxSolution_iff]
    intro x t
    have hjet := isManakovLaxJetAt_scalarRogueJet3 0 0 0 0 x t
    have hsol := isManakovLaxSolutionAt_of_jet_zero hjet
    simpa [hu0, hv0, lam1, R1] using hsol
  have hne : ∀ x t : ℝ, R1 x t ≠ 0 := by
    intro x t h0
    have hc0 := congrFun h0 0
    have hc1 := congrFun h0 1
    simp only [R1, polarizeJet_eq, polarizeVec_eq, scalarRogueJet3_zero_eq, scalarRogueJet_eq,
      scalarRoguePoly_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, pow_zero,
      one_smul] at hc0 hc1
    norm_num at hc0 hc1
    have h2 : (2 : ℂ) = 0 := by linear_combination hc0 - hc1
    norm_num at h2
  refine ⟨hlax, hne, fun hzero ↦ ?_⟩
  have hlax00 := (isManakovLaxSolutionAt_iff.mp (isManakovLaxSolution_iff.mp hlax 0 0)).1
  have hcov := darboux_covariance_space (u := u0) (v := v0) (lam1 := lam1) (lam := 0)
    (R1 := R1) (x := 0) (t := 0) (hne 0 0) hlax00
  rw [hcov.1.entrywiseDeriv_eq] at hzero
  have hdiff :
      (laxU (darbouxFieldU u0 lam1 R1) (darbouxFieldV v0 lam1 R1) 0 0 0 -
          laxU u_printed v_printed 0 0 0) *
        darbouxMatrix (R1 0 0) lam1 0 = 0 := by
    rw [sub_mul, ← hcov.2]
    exact hzero
  have hne1 : (0 : ℂ) ≠ lam1 := by
    intro h0
    have him := congrArg Complex.im h0
    norm_num [lam1] at him
  have hne2 : (0 : ℂ) ≠ star lam1 := by
    intro h0
    have him := congrArg Complex.im h0
    norm_num [lam1] at him
  have hunit : IsUnit (darbouxMatrix (R1 0 0) lam1 0) := isUnit_darbouxMatrix hne1 hne2
  have hU_eq :
      laxU (darbouxFieldU u0 lam1 R1) (darbouxFieldV v0 lam1 R1) 0 0 0 =
        laxU u_printed v_printed 0 0 0 := by
    rcases hunit with ⟨u, hu⟩
    have hsub :
        laxU (darbouxFieldU u0 lam1 R1) (darbouxFieldV v0 lam1 R1) 0 0 0 -
          laxU u_printed v_printed 0 0 0 = 0 := by
      calc
        laxU (darbouxFieldU u0 lam1 R1) (darbouxFieldV v0 lam1 R1) 0 0 0 -
            laxU u_printed v_printed 0 0 0 =
          ((laxU (darbouxFieldU u0 lam1 R1) (darbouxFieldV v0 lam1 R1) 0 0 0 -
              laxU u_printed v_printed 0 0 0) * (u : Matrix (Fin 3) (Fin 3) ℂ)) *
            ((u⁻¹ : Units (Matrix (Fin 3) (Fin 3) ℂ)) : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hu, hdiff, zero_mul]
    exact sub_eq_zero.mp hsub
  have h01 := congrFun (congrFun hU_eq 0) 1
  simp only [laxU_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matrixE_apply,
    potentialQ_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
    neg_inj] at h01
  have hR00 : R1 0 0 = ![1, -1, 0] := by
    ext i
    fin_cases i <;>
      simp [R1, polarizeJet_eq, polarizeVec_eq, scalarRogueJet3_zero_eq, scalarRogueJet_eq,
        scalarRoguePoly_zero]
  have hnorm : vecNormSq (R1 0 0) = 2 := by
    rw [vecNormSq_def, hR00]
    norm_num
  have hu00 : u0 0 0 = 1 := by simp [hu0, unitPlaneWaveU_eq]
  rw [darbouxFieldU_def, darbouxStepU_def] at h01
  dsimp only [u_printed] at h01
  rw [hnorm, hu00, hR00] at h01
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_one, mul_neg, mul_one,
    Complex.ofReal_ofNat, lam1, star_mul, Complex.star_def, map_div₀, map_ofNat, Complex.conj_I]
    at h01
  norm_num at h01
  ring_nf at h01
  rw [I_sq] at h01
  norm_num at h01

/-- Counterexample to the printed first-order rogue wave formula in Equation (32) of `PRE.tex`:
for `(a, b) = (1, 0)` and `α = 1`, the printed field `u_{Eq32}(x, t)` fails the focusing Manakov
PDE at `(x, t) = (0, 1)`, where `manakovResidualU u_{Eq32} 0 0 1 ≠ 0`. -/
theorem erratum_eq32_not_manakov_solution :
    let u_eq32 (x t : ℝ) : ℂ :=
      let Q : ℂ := 4 * (x : ℂ) ^ 2 - 12 * (t : ℂ) * (x : ℂ) + 25 * (t : ℂ) ^ 2
      Complex.exp (I * (t : ℂ)) *
        (1 + (-4 * (Q - 1) + I * (32 * (t : ℂ))) / (2 * (Q + 1)))
    manakovResidualU u_eq32 0 0 1 ≠ 0 := by
  intro u_eq32
  let ep : ℝ → ℂ := fun t ↦ Complex.exp (I * (t : ℂ))
  let Q : ℝ → ℝ → ℂ := fun x t ↦
    4 * (x : ℂ) ^ 2 - 12 * (t : ℂ) * (x : ℂ) + 25 * (t : ℂ) ^ 2
  let G : ℝ → ℝ → ℂ := fun x t ↦
    1 + (-4 * (Q x t - 1) + I * (32 * (t : ℂ))) / (2 * (Q x t + 1))
  have hY (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hS (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hep1 : HasDerivAt ep (I * ep 1) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) (I * 1) 1 := (hS 1).const_mul I
    have hcomp :
        HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (s : ℂ)))
          (Complex.exp (I * ((1 : ℝ) : ℂ)) * (I * 1)) (1 : ℝ) :=
      (Complex.hasDerivAt_exp (I * ((1 : ℝ) : ℂ))).comp (1 : ℝ) hlin
    refine hcomp.congr_deriv ?_
    simp [ep]
    ring
  have hQX1 (x : ℝ) : HasDerivAt (fun y ↦ Q y 1) (8 * (x : ℂ) - 12) x := by
    have hd := ((((hY x).pow 2).const_mul (4 : ℂ)).sub
      ((hY x).const_mul (12 * ((1 : ℝ) : ℂ)))).add_const (25 * ((1 : ℝ) : ℂ) ^ 2)
    refine hd.congr_deriv ?_
    simp
    ring
  have hQT1 : HasDerivAt (fun s ↦ Q 0 s) 50 1 := by
    have hd := ((((hS 1).const_mul (12 : ℂ)).mul_const ((0 : ℝ) : ℂ)).const_sub
      (4 * ((0 : ℝ) : ℂ) ^ 2)).add (((hS 1).pow 2).const_mul (25 : ℂ))
    refine hd.congr_deriv ?_
    simp
    norm_num
  have hQne_x (x : ℝ) : 2 * (Q x 1 + 1) ≠ 0 := by
    have heq : 2 * (Q x 1 + 1) = (((8 * (x - 3 / 2) ^ 2 + 34 : ℝ) : ℂ)) := by
      dsimp [Q]
      push_cast
      ring
    rw [heq]
    refine Complex.ofReal_ne_zero.mpr ?_
    nlinarith [sq_nonneg (x - 3 / 2)]
  have hQne_t : 2 * (Q 0 1 + 1) ≠ 0 := hQne_x 0
  have hGX1 (x : ℝ) :
      HasDerivAt (fun y ↦ G y 1)
        ((-4 * (8 * (x : ℂ) - 12) * (2 * (Q x 1 + 1)) -
          (-4 * (Q x 1 - 1) + I * 32) * (2 * (8 * (x : ℂ) - 12))) / (2 * (Q x 1 + 1)) ^ 2) x := by
    have hnum : HasDerivAt (fun y ↦ -4 * (Q y 1 - 1) + I * (32 * ((1 : ℝ) : ℂ)))
        (-4 * (8 * (x : ℂ) - 12)) x := by
      have hd := (((hQX1 x).sub_const (1 : ℂ)).const_mul (-4 : ℂ)).add_const
        (I * (32 * ((1 : ℝ) : ℂ)))
      refine hd.congr_deriv ?_
      simp
    have hden : HasDerivAt (fun y ↦ 2 * (Q y 1 + 1)) (2 * (8 * (x : ℂ) - 12)) x := by
      have hd := ((hQX1 x).add_const (1 : ℂ)).const_mul (2 : ℂ)
      refine hd.congr_deriv ?_
      simp
    have hdiv := (hnum.div hden (hQne_x x)).const_add (1 : ℂ)
    refine hdiv.congr_deriv ?_
    simp
  have hpx1 :
      (fun x : ℝ ↦ partialX u_eq32 x 1) =
        fun x : ℝ ↦ ep 1 *
          ((-4 * (8 * (x : ℂ) - 12) * (2 * (Q x 1 + 1)) -
            (-4 * (Q x 1 - 1) + I * 32) * (2 * (8 * (x : ℂ) - 12))) /
              (2 * (Q x 1 + 1)) ^ 2) := by
    funext x
    have hfn : (fun y ↦ u_eq32 y 1) = fun y ↦ ep 1 * G y 1 := rfl
    rw [partialX_def, hfn, ((hGX1 x).const_mul (ep 1)).deriv]
  have hnum0 :
      HasDerivAt (fun y : ℝ ↦
        -4 * (8 * (y : ℂ) - 12) * (2 * (Q y 1 + 1)) -
          (-4 * (Q y 1 - 1) + I * 32) * (2 * (8 * (y : ℂ) - 12)))
        (-4 * 8 * (2 * (Q 0 1 + 1)) + (-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) -
          ((-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) +
            (-4 * (Q 0 1 - 1) + I * 32) * (2 * 8))) (0 : ℝ) := by
    have hA : HasDerivAt (fun y : ℝ ↦ -4 * (8 * (y : ℂ) - 12)) (-4 * 8) (0 : ℝ) := by
      have hd := (((hY 0).const_mul (8 : ℂ)).sub_const (12 : ℂ)).const_mul (-4 : ℂ)
      refine hd.congr_deriv ?_
      ring
    have hB : HasDerivAt (fun y : ℝ ↦ 2 * (Q y 1 + 1)) (2 * (8 * (0 : ℂ) - 12)) (0 : ℝ) := by
      have hd := ((hQX1 0).add_const (1 : ℂ)).const_mul (2 : ℂ)
      refine hd.congr_deriv ?_
      simp
    have hC : HasDerivAt (fun y : ℝ ↦ -4 * (Q y 1 - 1) + I * 32)
        (-4 * (8 * (0 : ℂ) - 12)) (0 : ℝ) := by
      have hd := (((hQX1 0).sub_const (1 : ℂ)).const_mul (-4 : ℂ)).add_const (I * 32)
      refine hd.congr_deriv ?_
      simp
    have hD : HasDerivAt (fun y : ℝ ↦ 2 * (8 * (y : ℂ) - 12)) (2 * 8) (0 : ℝ) := by
      have hd := (((hY 0).const_mul (8 : ℂ)).sub_const (12 : ℂ)).const_mul (2 : ℂ)
      refine hd.congr_deriv ?_
      ring
    exact (hA.mul hB).sub (hC.mul hD)
  have hden0 :
      HasDerivAt (fun y : ℝ ↦ (2 * (Q y 1 + 1)) ^ 2)
        (2 * (2 * (Q 0 1 + 1)) * (2 * (8 * (0 : ℂ) - 12))) (0 : ℝ) := by
    have hB : HasDerivAt (fun y : ℝ ↦ 2 * (Q y 1 + 1)) (2 * (8 * (0 : ℂ) - 12)) (0 : ℝ) := by
      have hd := ((hQX1 0).add_const (1 : ℂ)).const_mul (2 : ℂ)
      refine hd.congr_deriv ?_
      simp
    have hd := hB.pow 2
    refine hd.congr_deriv ?_
    ring
  have hUxx01 :
      HasDerivAt (fun y ↦ partialX u_eq32 y 1)
        (ep 1 *
          (((-4 * 8 * (2 * (Q 0 1 + 1)) +
              (-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) -
              ((-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) +
                (-4 * (Q 0 1 - 1) + I * 32) * (2 * 8))) * (2 * (Q 0 1 + 1)) ^ 2 -
            (-4 * (8 * (0 : ℂ) - 12) * (2 * (Q 0 1 + 1)) -
              (-4 * (Q 0 1 - 1) + I * 32) * (2 * (8 * (0 : ℂ) - 12))) *
              (2 * (2 * (Q 0 1 + 1)) * (2 * (8 * (0 : ℂ) - 12)))) /
            ((2 * (Q 0 1 + 1)) ^ 2) ^ 2)) (0 : ℝ) := by
    rw [hpx1]
    exact (hnum0.div hden0 (pow_ne_zero 2 hQne_t)).const_mul (ep 1)
  have hGT1 :
      HasDerivAt (fun s ↦ G 0 s)
        (((-4 * 50 + I * 32) * (2 * (Q 0 1 + 1)) -
          (-4 * (Q 0 1 - 1) + I * (32 * ((1 : ℝ) : ℂ))) * (2 * 50)) /
          (2 * (Q 0 1 + 1)) ^ 2) 1 := by
    have hnum : HasDerivAt (fun s ↦ -4 * (Q 0 s - 1) + I * (32 * (s : ℂ)))
        (-4 * 50 + I * 32) 1 := by
      have hd := (((hQT1.sub_const (1 : ℂ)).const_mul (-4 : ℂ)).add
        (((hS 1).const_mul (32 : ℂ)).const_mul I))
      refine hd.congr_deriv ?_
      simp
    have hden : HasDerivAt (fun s ↦ 2 * (Q 0 s + 1)) (2 * 50) 1 := by
      have hd := ((hQT1.add_const (1 : ℂ)).const_mul (2 : ℂ))
      refine hd.congr_deriv ?_
      simp
    have hdiv := (hnum.div hden hQne_t).const_add (1 : ℂ)
    refine hdiv.congr_deriv ?_
    simp
  have hUt01 :
      HasDerivAt (fun s ↦ u_eq32 0 s)
        (I * ep 1 * G 0 1 +
          ep 1 * (((-4 * 50 + I * 32) * (2 * (Q 0 1 + 1)) -
            (-4 * (Q 0 1 - 1) + I * (32 * ((1 : ℝ) : ℂ))) * (2 * 50)) /
            (2 * (Q 0 1 + 1)) ^ 2)) 1 := by
    have hfn : (fun s ↦ u_eq32 0 s) = fun s ↦ ep s * G 0 s := rfl
    rw [hfn]
    exact hep1.mul hGT1
  have hexp_norm : ‖ep 1‖ = 1 := by
    have heq : I * (1 : ℂ) = ((1 : ℝ) : ℂ) * I := by simp
    dsimp [ep]
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hnorm_u : ((‖u_eq32 0 1‖ ^ 2 : ℝ) : ℂ) = G 0 1 * (starRingEnd ℂ) (G 0 1) := by
    have hval : u_eq32 0 1 = ep 1 * G 0 1 := rfl
    rw [hval, norm_mul, hexp_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [manakovResidualU_def, partialT_def, partialXX_def, hUt01.deriv, hUxx01.deriv]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  rw [hnorm_u]
  have hval : u_eq32 0 1 = ep 1 * G 0 1 := rfl
  rw [hval]
  have hG_eval : G 0 1 = (-11 + 8 * I) / 13 := by
    dsimp [G, Q]
    norm_num
    ring
  have hG_star : (starRingEnd ℂ) (G 0 1) = (-11 - 8 * I) / 13 := by
    rw [hG_eval]
    simp only [map_div₀, map_add, map_neg, map_mul, Complex.conj_ofNat, Complex.conj_I]
    ring
  rw [hG_star, hG_eval]
  dsimp [Q]
  intro hres
  have hexp_ne : ep 1 ≠ 0 := Complex.exp_ne_zero _
  have hfactor :
      ep 1 *
          (I * (I * ((-11 + 8 * I) / 13) +
              ((-4 * 50 + I * 32) * (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) -
                (-4 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 - 1) + I * (32 * 1)) *
                  (2 * 50)) /
                (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) ^ 2) +
            1 / 2 *
              (((-4 * 8 * (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) +
                  (-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) -
                  ((-4 * (8 * (0 : ℂ) - 12)) * (2 * (8 * (0 : ℂ) - 12)) +
                    (-4 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 - 1) + I * 32) *
                      (2 * 8))) *
                  (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) ^ 2 -
                (-4 * (8 * (0 : ℂ) - 12) *
                    (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) -
                  (-4 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 - 1) + I * 32) *
                    (2 * (8 * (0 : ℂ) - 12))) *
                  (2 * (2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) *
                    (2 * (8 * (0 : ℂ) - 12)))) /
                ((2 * (4 * (0 : ℂ) ^ 2 - 12 * 1 * 0 + 25 * 1 ^ 2 + 1)) ^ 2) ^ 2) +
            (-11 + 8 * I) / 13 * ((-11 + 8 * I) / 13 * ((-11 - 8 * I) / 13))) = 0 := by
    linear_combination hres
  rcases mul_eq_zero.mp hfactor with h0 | hval0
  · exact hexp_ne h0
  · have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ', I_sq]; ring
    ring_nf at hval0
    rw [hI3, I_sq] at hval0
    have hre := congrArg Complex.re hval0
    norm_num at hre

/-- Counterexample to the printed leading eigenvector `R₁^{[0]}` in Section 6 (Appendix) of
`PRE.tex`: for `a = 1, b = 0, α = 1, β = 1`, the printed vector `R₁^{[0]}(x, t)` fails the
spatial Manakov Lax equation `∂_x R₁^{[0]} = U(u[0], v[0], λ) R₁^{[0]}` at `(x, t) = (0, 0)` for
every spectral parameter `λ ∈ ℂ`. -/
theorem erratum_appendix_R10_not_lax_solution :
    let c : ℂ := ((Real.sqrt 2 : ℂ) / 2) * (1 - I)
    let r10 (x t : ℝ) : ℂ :=
      c * (-2 * (x : ℂ) + 3 * (t : ℂ) - 4 * I * (t : ℂ) - 1) *
        Complex.exp (-2 * (x : ℂ) + 2 * (t : ℂ) - (7 / 2 : ℂ) * I * (t : ℂ))
    let s10 (x t : ℝ) : ℂ :=
      c * (-2 * (x : ℂ) + 3 * (t : ℂ) - 4 * I * (t : ℂ) + 1) *
        Complex.exp (-2 * (x : ℂ) + 2 * (t : ℂ) - (9 / 2 : ℂ) * I * (t : ℂ))
    let R10 (x t : ℝ) : Fin 3 → ℂ := ![r10 x t, s10 x t, 0]
    ∀ lam : ℂ, ¬ IsManakovLaxSolution (planeWaveU 1 0) (planeWaveV 1 0) lam R10 := by
  intro c r10 s10 R10 lam hsol
  have hx := (isManakovLaxSolutionAt_iff.mp (isManakovLaxSolution_iff.mp hsol 0 0)).1
  have hY : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Complex.exp (-2 * (y : ℂ) + 2 * ((0 : ℝ) : ℂ) -
          (7 / 2 : ℂ) * I * ((0 : ℝ) : ℂ))) (-2) 0 := by
    have hl : HasDerivAt (fun y : ℝ ↦ -2 * (y : ℂ) + 2 * ((0 : ℝ) : ℂ) -
        (7 / 2 : ℂ) * I * ((0 : ℝ) : ℂ)) (-2) 0 := by
      have hd := (((hY.const_mul (-2 : ℂ)).add_const (2 * ((0 : ℝ) : ℂ))).sub_const
        ((7 / 2 : ℂ) * I * ((0 : ℝ) : ℂ)))
      refine hd.congr_deriv ?_
      ring
    have hc := (Complex.hasDerivAt_exp (-2 * ((0 : ℝ) : ℂ) + 2 * ((0 : ℝ) : ℂ) -
      (7 / 2 : ℂ) * I * ((0 : ℝ) : ℂ))).comp 0 hl
    refine hc.congr_deriv ?_
    simp
  have hexp_s :
      HasDerivAt (fun y : ℝ ↦ Complex.exp (-2 * (y : ℂ) + 2 * ((0 : ℝ) : ℂ) -
          (9 / 2 : ℂ) * I * ((0 : ℝ) : ℂ))) (-2) 0 := by
    have hl : HasDerivAt (fun y : ℝ ↦ -2 * (y : ℂ) + 2 * ((0 : ℝ) : ℂ) -
        (9 / 2 : ℂ) * I * ((0 : ℝ) : ℂ)) (-2) 0 := by
      have hd := (((hY.const_mul (-2 : ℂ)).add_const (2 * ((0 : ℝ) : ℂ))).sub_const
        ((9 / 2 : ℂ) * I * ((0 : ℝ) : ℂ)))
      refine hd.congr_deriv ?_
      ring
    have hc := (Complex.hasDerivAt_exp (-2 * ((0 : ℝ) : ℂ) + 2 * ((0 : ℝ) : ℂ) -
      (9 / 2 : ℂ) * I * ((0 : ℝ) : ℂ))).comp 0 hl
    refine hc.congr_deriv ?_
    simp
  have hr_deriv : HasDerivAt (fun y ↦ R10 y 0 0) 0 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (-2 * (y : ℂ) + 3 * ((0 : ℝ) : ℂ) -
        4 * I * ((0 : ℝ) : ℂ) - 1)) (c * (-2)) 0 := by
      have hd := ((((hY.const_mul (-2 : ℂ)).add_const (3 * ((0 : ℝ) : ℂ))).sub_const
        (4 * I * ((0 : ℝ) : ℂ))).sub_const (1 : ℂ)).const_mul c
      refine hd.congr_deriv ?_
      ring
    change HasDerivAt (fun y ↦ r10 y 0) 0 0
    refine (hlin.mul hexp).congr_deriv ?_
    simp
  have hs_deriv : HasDerivAt (fun y ↦ R10 y 0 1) (-4 * c) 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (-2 * (y : ℂ) + 3 * ((0 : ℝ) : ℂ) -
        4 * I * ((0 : ℝ) : ℂ) + 1)) (c * (-2)) 0 := by
      have hd := ((((hY.const_mul (-2 : ℂ)).add_const (3 * ((0 : ℝ) : ℂ))).sub_const
        (4 * I * ((0 : ℝ) : ℂ))).add_const (1 : ℂ)).const_mul c
      refine hd.congr_deriv ?_
      ring
    change HasDerivAt (fun y ↦ s10 y 0) (-4 * c) 0
    refine (hlin.mul hexp_s).congr_deriv ?_
    simp
    ring
  have h0 := (hx 0).unique hr_deriv
  have h1 := (hx 1).unique hs_deriv
  simp only [mulVec, dotProduct, Fin.isValue, laxU_def, planeWaveU_eq, ofReal_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one, ofReal_zero, mul_zero,
    exp_zero, planeWaveV_eq, Matrix.add_apply, Matrix.smul_apply, matrixE_apply, ↓reduceIte,
    neg_mul, smul_eq_mul, mul_ite, mul_neg, potentialQ_apply, neg_zero, ite_self, sub_self,
    zero_sub, zero_add, Fin.sum_univ_three, zero_ne_one, cons_val_zero, neg_neg, cons_val_one,
    one_mul, Fin.reduceEq, cons_val, one_ne_zero, star_one, R10, r10, s10] at h0 h1
  have hcomb : 7 * c = 0 := by
    linear_combination 2 * h1 - h0
  have hc0 : c = 0 := (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
  dsimp [c] at hc0
  have him := congrArg Complex.im hc0
  norm_num at him

end Papers.arxiv_1605_06132
