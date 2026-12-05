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

public import Papers.arxiv_1605_06132.DarbouxCovariance
public import Papers.arxiv_1605_06132.GeneralizedDarboux

/-!
# Lax Jet Propagation and Recursive N-Step Generalized Darboux Transformation

Formalizes the Taylor jet equations of the `3 × 3` Manakov Lax pair at a degenerate spectral
parameter `λ₁`, proves that one Darboux transformation maps an `(N + 1)`-jet into an `N`-jet,
links the recursive jet hierarchy `J_k` to `generalizedDarbouxJetVec`, and deduces that the
`N`-step generalized Darboux transformation produces exact solutions to the focusing Manakov
system (Equations (25)–(28)).

## Main declarations

- `Papers.arxiv_1605_06132.IsManakovLaxJetAt`
- `Papers.arxiv_1605_06132.darbouxStepJet`
- `Papers.arxiv_1605_06132.darboux_maps_laxJetAt`
- `Papers.arxiv_1605_06132.iteratedGeneralizedDarboux`
- `Papers.arxiv_1605_06132.iteratedGeneralizedDarboux_lax_solution`
- `Papers.arxiv_1605_06132.iteratedGeneralizedDarboux_preserves_manakov`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (25)–(28)).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix

/-! ### Taylor Jet of the Manakov Lax Pair at `λ₁` -/

/-- First-order `δ`-coefficient `3 λ₁ E + (3/2) Q(u, v)` of `laxV u v (λ₁ + δ) x t`. -/
@[expose] noncomputable def laxVFirstOrder (u v : ℝ → ℝ → ℂ) (lam1 : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (3 * lam1) • matrixE + (3 / 2 : ℂ) • potentialQ (u x t) (v x t)

/-- Second-order `δ²`-coefficient `(3/2) E` of `laxV u v (λ₁ + δ) x t`. -/
@[expose] noncomputable def laxVSecondOrder : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 / 2 : ℂ) • matrixE

/-- Pointwise `N`-jet condition at `(x, t)` for a sequence `R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ`
representing the Taylor expansion `R(λ₁ + δ) = ∑_{m=0}^{N-1} δ^m R^{[m]}` of a solution to the
Manakov Lax pair at `λ₁ + δ`. -/
def IsManakovLaxJetAt (u v : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) (N : ℕ) (x t : ℝ) : Prop :=
  ∀ m < N,
    (∀ i : Fin 3,
      HasDerivAt (fun y ↦ R_jet m y t i)
        ((laxU u v lam1 x t *ᵥ R_jet m x t +
          (if 1 ≤ m then matrixE *ᵥ R_jet (m - 1) x t else 0)) i) x) ∧
    (∀ i : Fin 3,
      HasDerivAt (fun s ↦ R_jet m x s i)
        ((laxV u v lam1 x t *ᵥ R_jet m x t +
          (if 1 ≤ m then laxVFirstOrder u v lam1 x t *ᵥ R_jet (m - 1) x t else 0) +
          (if 2 ≤ m then laxVSecondOrder *ᵥ R_jet (m - 2) x t else 0)) i) t)

/-- Definitional characterization of `IsManakovLaxJetAt`. -/
theorem isManakovLaxJetAt_iff {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {N : ℕ} {x t : ℝ} :
    IsManakovLaxJetAt u v lam1 R_jet N x t ↔
      ∀ m < N,
        (∀ i : Fin 3,
          HasDerivAt (fun y ↦ R_jet m y t i)
            ((laxU u v lam1 x t *ᵥ R_jet m x t +
              (if 1 ≤ m then matrixE *ᵥ R_jet (m - 1) x t else 0)) i) x) ∧
        (∀ i : Fin 3,
          HasDerivAt (fun s ↦ R_jet m x s i)
            ((laxV u v lam1 x t *ᵥ R_jet m x t +
              (if 1 ≤ m then laxVFirstOrder u v lam1 x t *ᵥ R_jet (m - 1) x t else 0) +
              (if 2 ≤ m then laxVSecondOrder *ᵥ R_jet (m - 2) x t else 0)) i) t) :=
  Iff.rfl

/-- The leading (`m = 0`) component of any `(N + 1)`-jet is an exact Lax solution at `λ₁`. -/
theorem isManakovLaxSolutionAt_of_jet_zero {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {N : ℕ} {x t : ℝ}
    (hJet : IsManakovLaxJetAt u v lam1 R_jet (N + 1) x t) :
    IsManakovLaxSolutionAt u v lam1 (R_jet 0) x t := by
  have h0 := hJet 0 (Nat.zero_lt_succ N)
  rw [isManakovLaxSolutionAt_iff]
  simpa using h0

/-! ### One-Step Darboux Action on Lax Jets -/

/-- Shifted one-step Darboux jet transform: given a jet `R_jet` at `λ₁`, produces the reduced jet
`m ↦ R^{[m]} + T₁(R^{[0]}, λ₁) R^{[m + 1]}` whose `m = 0` term is `R₁[1] = R^{[0]} + T₁ R^{[1]}`. -/
@[expose] noncomputable def darbouxStepJet (lam1 : ℂ) (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ)
    (m : ℕ) (x t : ℝ) : Fin 3 → ℂ :=
  R_jet m x t + darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet (m + 1) x t

/-- Definitional expansion of `darbouxStepJet`. -/
theorem darbouxStepJet_def (lam1 : ℂ) (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ)
    (m : ℕ) (x t : ℝ) :
    darbouxStepJet lam1 R_jet m x t =
      R_jet m x t + darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet (m + 1) x t := rfl

private lemma darbouxMatrixAtBase_cov_x {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hR1_ne : R1 x t ≠ 0)
    (hLax1_x : ∀ i : Fin 3, HasDerivAt (fun y ↦ R1 y t i) ((laxU u v lam1 x t *ᵥ R1 x t) i) x) :
    let u1 := darbouxFieldU u lam1 R1
    let v1 := darbouxFieldV v lam1 R1
    let T1 : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun y s ↦ darbouxMatrixAtBase (R1 y s) lam1
    ∃ dT1x : Matrix (Fin 3) (Fin 3) ℂ,
      Matrix.HasEntryDerivAt (fun y ↦ T1 y t) dT1x x ∧
      dT1x + T1 x t * laxU u v lam1 x t = laxU u1 v1 lam1 x t * T1 x t ∧
      laxU u v lam1 x t + T1 x t * matrixE = laxU u1 v1 lam1 x t + matrixE * T1 x t := by
  intro u1 v1 T1
  have hT_eq (y s : ℝ) : darbouxMatrix (R1 y s) lam1 lam1 = T1 y s := by
    simpa [T1] using darbouxMatrix_add_eps (R1 y s) lam1 0
  have hT1_eq (y s : ℝ) :
      darbouxMatrix (R1 y s) lam1 (lam1 + 1) = (1 : Matrix (Fin 3) (Fin 3) ℂ) + T1 y s := by
    simpa [T1] using darbouxMatrix_add_eps (R1 y s) lam1 1
  have hsp0 :=
    darboux_covariance_space (u := u) (v := v) (lam1 := lam1) (lam := lam1) hR1_ne hLax1_x
  have hsp1 :=
    darboux_covariance_space (u := u) (v := v) (lam1 := lam1) (lam := lam1 + 1) hR1_ne hLax1_x
  dsimp only at hsp0 hsp1
  rcases hsp0 with ⟨hD0, hcov0⟩
  rcases hsp1 with ⟨hD1, hcov1⟩
  let dT0 := -((lam1 - star lam1) •
    (laxU u v lam1 x t * rankOneProj (R1 x t) -
      rankOneProj (R1 x t) * laxU u v (star lam1) x t -
      rankOneProj (R1 x t) * (laxU u v lam1 x t - laxU u v (star lam1) x t) *
        rankOneProj (R1 x t)))
  have hD0' : Matrix.HasEntryDerivAt (fun y ↦ T1 y t) dT0 x := by
    simpa only [hT_eq, dT0] using hD0
  have hcov0' : dT0 + T1 x t * laxU u v lam1 x t = laxU u1 v1 lam1 x t * T1 x t := by
    dsimp only [u1, v1, dT0]
    rwa [hT_eq] at hcov0
  have hU_shift (w1 w2 : ℝ → ℝ → ℂ) :
      laxU w1 w2 (lam1 + 1) x t = laxU w1 w2 lam1 x t + matrixE := by
    ext i j
    simp only [laxU_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcov1' :
      dT0 + (1 + T1 x t) * (laxU u v lam1 x t + matrixE) =
        (laxU u1 v1 lam1 x t + matrixE) * (1 + T1 x t) := by
    dsimp only [u1, v1, dT0]
    simpa only [hT1_eq, hU_shift] using hcov1
  refine ⟨dT0, hD0', hcov0', ?_⟩
  ext i j
  have h0 := congrFun (congrFun hcov0' i) j
  have h1 := congrFun (congrFun hcov1' i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at h0 h1 ⊢
  fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> linear_combination h1 - h0

private lemma darbouxMatrixAtBase_cov_t {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R1 : ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hR1_ne : R1 x t ≠ 0)
    (hLax1 : IsManakovLaxSolutionAt u v lam1 R1 x t) :
    let u1 := darbouxFieldU u lam1 R1
    let v1 := darbouxFieldV v lam1 R1
    let T1 : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun y s ↦ darbouxMatrixAtBase (R1 y s) lam1
    ∃ dT1t : Matrix (Fin 3) (Fin 3) ℂ,
      Matrix.HasEntryDerivAt (fun s ↦ T1 x s) dT1t t ∧
      dT1t + T1 x t * laxV u v lam1 x t = laxV u1 v1 lam1 x t * T1 x t ∧
      laxV u v lam1 x t + T1 x t * laxVFirstOrder u v lam1 x t =
        laxV u1 v1 lam1 x t + laxVFirstOrder u1 v1 lam1 x t * T1 x t ∧
      laxVFirstOrder u v lam1 x t + T1 x t * laxVSecondOrder =
        laxVFirstOrder u1 v1 lam1 x t + laxVSecondOrder * T1 x t := by
  intro u1 v1 T1
  have hT_eq (y s : ℝ) : darbouxMatrix (R1 y s) lam1 lam1 = T1 y s := by
    simpa [T1] using darbouxMatrix_add_eps (R1 y s) lam1 0
  have hTp_eq (y s : ℝ) :
      darbouxMatrix (R1 y s) lam1 (lam1 + 1) = (1 : Matrix (Fin 3) (Fin 3) ℂ) + T1 y s := by
    simpa [T1] using darbouxMatrix_add_eps (R1 y s) lam1 1
  have hTm_eq (y s : ℝ) :
      darbouxMatrix (R1 y s) lam1 (lam1 - 1) = (-1 : Matrix (Fin 3) (Fin 3) ℂ) + T1 y s := by
    have h1 := darbouxMatrix_add_eps (R1 y s) lam1 (-1)
    simpa [T1, sub_eq_add_neg] using h1
  have htm0 :=
    darboux_covariance_time (u := u) (v := v) (lam1 := lam1) (lam := lam1) hux hvx hR1_ne hLax1
  have htmp :=
    darboux_covariance_time (u := u) (v := v) (lam1 := lam1) (lam := lam1 + 1) hux hvx hR1_ne hLax1
  have htmm :=
    darboux_covariance_time (u := u) (v := v) (lam1 := lam1) (lam := lam1 - 1) hux hvx hR1_ne hLax1
  dsimp only at htm0 htmp htmm
  rcases htm0 with ⟨hD0, hcov0⟩
  rcases htmp with ⟨hDp, hcovp⟩
  rcases htmm with ⟨hDm, hcovm⟩
  let dT0 := -((lam1 - star lam1) •
    (laxV u v lam1 x t * rankOneProj (R1 x t) -
      rankOneProj (R1 x t) * laxV u v (star lam1) x t -
      rankOneProj (R1 x t) * (laxV u v lam1 x t - laxV u v (star lam1) x t) *
        rankOneProj (R1 x t)))
  have hD0' : Matrix.HasEntryDerivAt (fun s ↦ T1 x s) dT0 t := by
    simpa only [hT_eq, dT0] using hD0
  have hcov0' : dT0 + T1 x t * laxV u v lam1 x t = laxV u1 v1 lam1 x t * T1 x t := by
    dsimp only [u1, v1, dT0]
    rwa [hT_eq] at hcov0
  have hVp_shift (w1 w2 : ℝ → ℝ → ℂ) :
      laxV w1 w2 (lam1 + 1) x t =
        laxV w1 w2 lam1 x t + laxVFirstOrder w1 w2 lam1 x t + laxVSecondOrder := by
    ext i j
    simp only [laxV_def, laxVFirstOrder, laxVSecondOrder, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hVm_shift (w1 w2 : ℝ → ℝ → ℂ) :
      laxV w1 w2 (lam1 - 1) x t =
        laxV w1 w2 lam1 x t - laxVFirstOrder w1 w2 lam1 x t + laxVSecondOrder := by
    ext i j
    simp only [laxV_def, laxVFirstOrder, laxVSecondOrder, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hcovp' :
      dT0 + (1 + T1 x t) *
        (laxV u v lam1 x t + laxVFirstOrder u v lam1 x t + laxVSecondOrder) =
      (laxV u1 v1 lam1 x t + laxVFirstOrder u1 v1 lam1 x t + laxVSecondOrder) *
        (1 + T1 x t) := by
    dsimp only [u1, v1, dT0]
    simpa only [hTp_eq, hVp_shift] using hcovp
  have hcovm' :
      dT0 + (-1 + T1 x t) *
        (laxV u v lam1 x t - laxVFirstOrder u v lam1 x t + laxVSecondOrder) =
      (laxV u1 v1 lam1 x t - laxVFirstOrder u1 v1 lam1 x t + laxVSecondOrder) *
        (-1 + T1 x t) := by
    dsimp only [u1, v1, dT0]
    simpa only [hTm_eq, hVm_shift] using hcovm
  refine ⟨dT0, hD0', hcov0', ?_, ?_⟩
  · ext i j
    have h0 := congrFun (congrFun hcov0' i) j
    have hp := congrFun (congrFun hcovp' i) j
    have hm := congrFun (congrFun hcovm' i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.neg_apply, Fin.sum_univ_three] at h0 hp hm ⊢
    fin_cases i <;> fin_cases j <;> simp at h0 hp hm ⊢ <;> linear_combination (hp - hm) / 2
  · ext i j
    have h0 := congrFun (congrFun hcov0' i) j
    have hp := congrFun (congrFun hcovp' i) j
    have hm := congrFun (congrFun hcovm' i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.neg_apply, Fin.sum_univ_three] at h0 hp hm ⊢
    fin_cases i <;> fin_cases j <;> simp at h0 hp hm ⊢ <;> linear_combination (hp + hm - 2 * h0) / 2

/-- One Darboux step maps an `(N + 1)`-jet at `λ₁` for `(u, v)` to an `N`-jet at `λ₁` for
`(u[1], v[1])`. -/
theorem darboux_maps_laxJetAt {u v : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {N : ℕ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hne : R_jet 0 x t ≠ 0)
    (hJet : IsManakovLaxJetAt u v lam1 R_jet (N + 1) x t) :
    IsManakovLaxJetAt (darbouxFieldU u lam1 (R_jet 0)) (darbouxFieldV v lam1 (R_jet 0))
      lam1 (darbouxStepJet lam1 R_jet) N x t := by
  have hLax0 := isManakovLaxSolutionAt_of_jet_zero hJet
  have hLax0' := isManakovLaxSolutionAt_iff.mp hLax0
  rcases darbouxMatrixAtBase_cov_x hne hLax0'.1 with ⟨dT1x, hD1x, hcx0, hcx1⟩
  rcases darbouxMatrixAtBase_cov_t hux hvx hne hLax0 with ⟨dT1t, hD1t, hct0, hct1, hct2⟩
  have hker : darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet 0 x t = 0 :=
    darbouxMatrixAtBase_mulVec_self hne lam1
  intro m hm
  have hJm := hJet m (Nat.lt_succ_of_lt hm)
  have hJm1 := hJet (m + 1) (Nat.succ_lt_succ hm)
  have hnot1 : ¬(1 ≤ 0) := by omega
  have hnot2 : ¬(2 ≤ 0) := by omega
  have hnot2' : ¬(2 ≤ 1) := by omega
  constructor
  · intro i
    have hd := (hJm.1 i).add (hD1x.mulVec hJm1.1 i)
    refine hd.congr_deriv ?_
    have hmul0 := congrFun (congrArg (fun M ↦ M *ᵥ R_jet (m + 1) x t) hcx0) i
    have hmul1 := congrFun (congrArg (fun M ↦ M *ᵥ R_jet m x t) hcx1) i
    rcases m with _ | m'
    · have hker_E : (matrixE *ᵥ (darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet 0 x t)) i = 0 := by
        rw [hker, Matrix.mulVec_zero, Pi.zero_apply]
      simp only [hnot1, le_refl, ↓reduceIte, Nat.sub_self, add_zero, zero_add, Pi.zero_apply,
        darbouxStepJet_def, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Pi.add_apply] at hmul0 hmul1 hker_E ⊢
      linear_combination hmul0 + hmul1 + hker_E
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, darbouxStepJet_def,
        Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply] at hmul0 hmul1 ⊢
      linear_combination hmul0 + hmul1
  · intro i
    have hd := (hJm.2 i).add (hD1t.mulVec hJm1.2 i)
    refine hd.congr_deriv ?_
    have hmul0 := congrFun (congrArg (fun M ↦ M *ᵥ R_jet (m + 1) x t) hct0) i
    have hmul1 := congrFun (congrArg (fun M ↦ M *ᵥ R_jet m x t) hct1) i
    rcases m with _ | _ | m''
    · have hker_V1 :
          (laxVFirstOrder (darbouxFieldU u lam1 (R_jet 0))
              (darbouxFieldV v lam1 (R_jet 0)) lam1 x t *ᵥ
            (darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet 0 x t)) i = 0 := by
        rw [hker, Matrix.mulVec_zero, Pi.zero_apply]
      simp only [hnot1, hnot2, hnot2', le_refl, ↓reduceIte, Nat.sub_self, add_zero, zero_add,
        Pi.zero_apply, darbouxStepJet_def, Matrix.add_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Pi.add_apply] at hmul0 hmul1 hker_V1 ⊢
      linear_combination hmul0 + hmul1 + hker_V1
    · have hker_V2 :
          (laxVSecondOrder *ᵥ
            (darbouxMatrixAtBase (R_jet 0 x t) lam1 *ᵥ R_jet 0 x t)) i = 0 := by
        rw [hker, Matrix.mulVec_zero, Pi.zero_apply]
      have hmul2 := congrFun (congrArg (fun M ↦ M *ᵥ R_jet 0 x t) hct2) i
      simp only [Matrix.add_mulVec, Pi.add_apply] at hmul0 hmul1
      simp only [le_refl, Nat.le_add_left, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel, hnot2',
        add_zero, zero_add, Pi.zero_apply, darbouxStepJet_def, Matrix.add_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply] at hmul2 hker_V2 ⊢
      linear_combination hmul0 + hmul1 + hmul2 + hker_V2
    · have hmul2_next := congrFun (congrArg (fun M ↦ M *ᵥ R_jet (m'' + 1) x t) hct2) i
      have hidx1 : m'' + 1 + 1 - 2 = m'' := by omega
      have hidx2 : m'' + 1 + 1 + 1 - 2 = m'' + 1 := by omega
      simp only [Matrix.add_mulVec, Pi.add_apply] at hmul0 hmul1 hmul2_next
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, hidx1, hidx2, darbouxStepJet_def,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
      linear_combination hmul0 + hmul1 + hmul2_next

/-! ### Recursive N-Step Generalized Darboux Transformation (Equations (25)–(28)) -/

/-- Recursive `N`-step generalized Darboux state `(u[N], v[N], J_N)` generated by a single
degenerate spectral parameter `λ₁` and a seed Lax jet `R_jet`: at step `0`, `(u0, v0, R_jet)`; at
step `k + 1`, `R₁[k] = J_k 0` dresses `(u[k], v[k])` to `(u[k+1], v[k+1])` and shifts the jet via
`darbouxStepJet`. -/
@[expose] noncomputable def iteratedGeneralizedDarboux (u0 v0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) :
    ℕ → (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℕ → ℝ → ℝ → Fin 3 → ℂ)
  | 0 => (u0, v0, R_jet)
  | k + 1 =>
    let prev := iteratedGeneralizedDarboux u0 v0 lam1 R_jet k
    let uk := prev.1
    let vk := prev.2.1
    let Jk := prev.2.2
    (darbouxFieldU uk lam1 (Jk 0),
      darbouxFieldV vk lam1 (Jk 0),
      darbouxStepJet lam1 Jk)

/-- Base step `N = 0` of `iteratedGeneralizedDarboux`. -/
@[simp]
theorem iteratedGeneralizedDarboux_zero (u0 v0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) :
    iteratedGeneralizedDarboux u0 v0 lam1 R_jet 0 = (u0, v0, R_jet) := rfl

/-- Exact equivalence between the `k`-th recursive jet `J_k` and the noncommutative elementary
symmetric matrix polynomial formula `generalizedDarbouxJetVec` (Equation (25)):
`J_k m x t = generalizedDarbouxJetVec Ts_k (fun r ↦ R_jet (m + r) x t)`. -/
theorem iteratedGeneralizedDarboux_jet_eq (u0 v0 : ℝ → ℝ → ℂ) (lam1 : ℂ)
    (R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) :
    ∀ k m : ℕ,
      let Ts := (List.range k).reverse.map fun j ↦
        darbouxMatrixAtBase ((iteratedGeneralizedDarboux u0 v0 lam1 R_jet j).2.2 0 x t) lam1
      (iteratedGeneralizedDarboux u0 v0 lam1 R_jet k).2.2 m x t =
        generalizedDarbouxJetVec Ts (fun r ↦ R_jet (m + r) x t)
  | 0, m => by
    simp [iteratedGeneralizedDarboux, generalizedDarbouxJetVec_zero]
  | k + 1, m => by
    intro Ts
    let Ts_k := (List.range k).reverse.map fun j ↦
      darbouxMatrixAtBase ((iteratedGeneralizedDarboux u0 v0 lam1 R_jet j).2.2 0 x t) lam1
    let Tk := darbouxMatrixAtBase ((iteratedGeneralizedDarboux u0 v0 lam1 R_jet k).2.2 0 x t) lam1
    have hTs_cons : Ts = Tk :: Ts_k := by
      simp [Ts, Ts_k, Tk, List.range_succ, List.reverse_append]
    have ih0 := iteratedGeneralizedDarboux_jet_eq u0 v0 lam1 R_jet x t k m
    have ih1 := iteratedGeneralizedDarboux_jet_eq u0 v0 lam1 R_jet x t k (m + 1)
    dsimp only at ih0 ih1
    have hlen : Ts_k.length = k := by
      simp [Ts_k]
    dsimp only [iteratedGeneralizedDarboux, darbouxStepJet_def]
    rw [hTs_cons, ih0, ih1, generalizedDarbouxJetVec_def, generalizedDarbouxJetVec_def,
      generalizedDarbouxJetVec_def, List.length_cons, hlen]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [elemSymmMat_zero, elemSymmMat_cons_succ, Matrix.add_mulVec, Matrix.one_mulVec,
      Nat.add_zero, Finset.sum_add_distrib]
    conv_rhs =>
      lhs
      lhs
      rw [Finset.sum_range_succ]
    have htop : elemSymmMat Ts_k (k + 1) *ᵥ R_jet (m + (k + 1)) x t = 0 := by
      rw [elemSymmMat_eq_zero_of_lt_length Ts_k (m := k + 1) (by omega), Matrix.zero_mulVec]
    rw [htop, add_zero, Matrix.mulVec_sum]
    have hshift :
        (∑ j ∈ Finset.range (k + 1),
          Tk *ᵥ (elemSymmMat Ts_k j *ᵥ R_jet (m + 1 + j) x t)) =
        (∑ j ∈ Finset.range (k + 1),
          (Tk * elemSymmMat Ts_k j) *ᵥ R_jet (m + (j + 1)) x t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_mulVec, show m + 1 + j = m + (j + 1) by omega]
    rw [hshift]
    conv_lhs =>
      lhs
      rw [Finset.sum_range_succ']
    simp only [elemSymmMat_zero, Matrix.one_mulVec, Nat.add_zero]
    abel

/-- Inductive Lax jet propagation for `iteratedGeneralizedDarboux`: starting from an
`(N + M)`-jet at `λ₁`, after `N` non-degenerate Darboux steps `J_N` is an `M`-jet at `λ₁` for
`(u[N], v[N])`. -/
theorem iteratedGeneralizedDarboux_laxJetAt {u0 v0 : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ} :
    ∀ N M : ℕ,
      IsManakovLaxJetAt u0 v0 lam1 R_jet (N + M) x t →
      (∀ j < N,
        let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet j
        DifferentiableAt ℝ (fun y ↦ st.1 y t) x ∧
        DifferentiableAt ℝ (fun y ↦ st.2.1 y t) x ∧
        st.2.2 0 x t ≠ 0) →
      let stN := iteratedGeneralizedDarboux u0 v0 lam1 R_jet N
      IsManakovLaxJetAt stN.1 stN.2.1 lam1 stN.2.2 M x t
  | 0, M, hJet, _ => by
    simpa [iteratedGeneralizedDarboux] using hJet
  | N + 1, M, hJet, hStep => by
    have hJet' : IsManakovLaxJetAt u0 v0 lam1 R_jet (N + (M + 1)) x t := by
      rwa [show N + (M + 1) = N + 1 + M by omega]
    have hStepN : ∀ j < N,
        let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet j
        DifferentiableAt ℝ (fun y ↦ st.1 y t) x ∧
        DifferentiableAt ℝ (fun y ↦ st.2.1 y t) x ∧
        st.2.2 0 x t ≠ 0 :=
      fun j hj ↦ hStep j (Nat.lt_succ_of_lt hj)
    have ih := iteratedGeneralizedDarboux_laxJetAt N (M + 1) hJet' hStepN
    rcases hStep N (Nat.lt_succ_self N) with ⟨hux, hvx, hne⟩
    exact darboux_maps_laxJetAt hux hvx hne ih

/-- After `N` non-degenerate steps of `iteratedGeneralizedDarboux` starting from an `(N + 1)`-jet,
`R₁[N] = J_N 0` is an exact Lax solution at `λ₁` for `(u[N], v[N])`. -/
theorem iteratedGeneralizedDarboux_lax_solution {u0 v0 : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ} (N : ℕ)
    (hJet : IsManakovLaxJetAt u0 v0 lam1 R_jet (N + 1) x t)
    (hStep : ∀ j < N,
      let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet j
      DifferentiableAt ℝ (fun y ↦ st.1 y t) x ∧
      DifferentiableAt ℝ (fun y ↦ st.2.1 y t) x ∧
      st.2.2 0 x t ≠ 0) :
    let stN := iteratedGeneralizedDarboux u0 v0 lam1 R_jet N
    IsManakovLaxSolutionAt stN.1 stN.2.1 lam1 (stN.2.2 0) x t :=
  isManakovLaxSolutionAt_of_jet_zero (iteratedGeneralizedDarboux_laxJetAt N 1 hJet hStep)

/-- `N`-step generalized Darboux theorem for the focusing Manakov system (Equations (25)–(28)):
starting from a Manakov solution `(u0, v0)` and a `C²` Lax `N`-jet `R_jet` at `λ₁` on a
neighborhood of `(x, t)` whose intermediate generating vectors `J_j 0` (`j < N`) are nonvanishing
and regular near `(x, t)`, the `N`-th iterate `(u[N], v[N])` solves the Manakov system at
`(x, t)`. -/
theorem iteratedGeneralizedDarboux_preserves_manakov {u0 v0 : ℝ → ℝ → ℂ} {lam1 : ℂ}
    {R_jet : ℕ → ℝ → ℝ → Fin 3 → ℂ} {x t : ℝ} :
    ∀ N : ℕ,
      IsManakovSolutionAt u0 v0 x t →
      (∀ j < N,
        let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet j
        IsManakovRegularAt st.1 st.2.1 x t ∧
        ContDiffAt ℝ 2 (Function.uncurry (st.2.2 0)) (x, t) ∧
        st.2.2 0 x t ≠ 0 ∧
        ∀ᶠ p : ℝ × ℝ in nhds (x, t),
          DifferentiableAt ℝ (fun y ↦ st.1 y p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ st.2.1 y p.2) p.1 ∧
          st.2.2 0 p.1 p.2 ≠ 0 ∧
          IsManakovLaxSolutionAt st.1 st.2.1 lam1 (st.2.2 0) p.1 p.2) →
      IsManakovRegularAt
        (iteratedGeneralizedDarboux u0 v0 lam1 R_jet N).1
        (iteratedGeneralizedDarboux u0 v0 lam1 R_jet N).2.1 x t →
      IsManakovSolutionAt
        (iteratedGeneralizedDarboux u0 v0 lam1 R_jet N).1
        (iteratedGeneralizedDarboux u0 v0 lam1 R_jet N).2.1 x t
  | 0, hsol0, _, _ => by
    simpa [iteratedGeneralizedDarboux] using hsol0
  | N + 1, hsol0, hStep, hregN1 => by
    have hStepN : ∀ j < N,
        let st := iteratedGeneralizedDarboux u0 v0 lam1 R_jet j
        IsManakovRegularAt st.1 st.2.1 x t ∧
        ContDiffAt ℝ 2 (Function.uncurry (st.2.2 0)) (x, t) ∧
        st.2.2 0 x t ≠ 0 ∧
        ∀ᶠ p : ℝ × ℝ in nhds (x, t),
          DifferentiableAt ℝ (fun y ↦ st.1 y p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ st.2.1 y p.2) p.1 ∧
          st.2.2 0 p.1 p.2 ≠ 0 ∧
          IsManakovLaxSolutionAt st.1 st.2.1 lam1 (st.2.2 0) p.1 p.2 :=
      fun j hj ↦ hStep j (Nat.lt_succ_of_lt hj)
    rcases hStep N (Nat.lt_succ_self N) with ⟨hregN, hc2, hne, hloc⟩
    have ih := iteratedGeneralizedDarboux_preserves_manakov N hsol0 hStepN hregN
    exact darboux_preserves_manakov ih hc2 hne hloc hregN1

end Papers.arxiv_1605_06132
