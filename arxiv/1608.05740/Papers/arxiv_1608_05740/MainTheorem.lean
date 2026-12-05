module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Proof of a Conjecture of
   Kleinberg-Sawin-Speyer", arXiv:1608.05740, https://arxiv.org/abs/1608.05740. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05740.InductionAndRemaining

/-!
# Main Theorem and Kleinberg-Sawin-Speyer Conjecture (`arXiv:1608.05740`)

This module formalizes Section 5 ("Putting it all together") and the resolution of the
Kleinberg-Sawin-Speyer conjecture from Luke Pebody's *Proof of a Conjecture of
Kleinberg-Sawin-Speyer* (`arXiv:1608.05740`, *Discrete Analysis* 2018:13).

## Main declarations

- `compatibleFin_main` (Theorem 4, finite carrier): any three decreasing distributions on
  `Fin p` (`1 ≤ p`) with expectations summing to `p - 1` are compatible (with constant sum
  `p - 1`).
- `compatible_nat_main` (Theorem 4, `PMF ℕ` carrier): any three decreasing distributions on `ℕ`
  supported in `{0, ..., p - 1}` with expectations summing to `p - 1` are compatible.
- `optPsiDist_mem_deltaSet` and `psiDist_rhoVal_mem_deltaSet`: the maximal-entropy exponential
  distribution `ψ_ρ` lies in `Δ_p`.
- `lambdaVal_eq_lambdaPrimeVal`, `lambdaVal_eq_log_thetaVal`, and `exp_lambdaVal_eq_thetaVal`:
  `λ_p = λ'_p = log θ_p`, i.e., `e^{λ_p} = θ_p` (conjecture of Kleinberg-Sawin-Speyer).

## Source correspondence

In `pebody.tex`:
- Section 5 ("Putting it all together", Theorem 4): `compatibleFin_main` and `compatible_nat_main`.
- Lines 237-242 and 551-557 (`ψ_ρ ∈ Δ_p`, `e^{λ_p} = θ_p`): `optPsiDist_mem_deltaSet`,
  `psiDist_rhoVal_mem_deltaSet`, `lambdaVal_eq_log_thetaVal`, `exp_lambdaVal_eq_thetaVal`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_1608_05740

/-! ### Part A: Base-Case and Boundary Couplings -/

section Helpers

private lemma exists_coupling_sum_pred_of_areCompatibleFin {p : ℕ} (hp : 1 ≤ p)
    {π₁ π₂ π₃ : PMF (Fin p)} (hc : AreCompatibleFin π₁ π₂ π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1) :
    ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = π₁ ∧
      μ.map (fun t ↦ t.2.1) = π₂ ∧
      μ.map (fun t ↦ t.2.2) = π₃ ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1 := by
  rcases hc with ⟨μ, c, h1, h2, h3, hsupp⟩
  have hcr := eq_pmfExpectFin_add_of_areCompatibleFin h1 h2 h3 hsupp
  rw [hexp] at hcr
  have hcp : (c : ℝ) = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]; exact hcr
  have hceq : c = p - 1 := by exact_mod_cast hcp
  subst hceq
  exact ⟨μ, h1, h2, h3, hsupp⟩

private lemma isDecreasingFinPMF_uniformIicPMF (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k < p) :
    IsDecreasingFinPMF (uniformIicPMF p hp k hk) := by
  rw [uniformIicPMF_def]
  exact isDecreasingFinPMF_hatPMF _

private lemma uniformIicPMF_last_zero {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : k < p - 1) :
    uniformIicPMF p hp k (by omega) ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 0 := by
  rw [uniformIicPMF_apply]
  have hnot : ¬ p - 1 ≤ k := by omega
  simp [hnot]

private lemma vMixPMF_last_zero {p : ℕ} (hp : 1 ≤ p) {y z : ℕ} (hy : y < p)
    (hz : z < p - 1) (hyz : y < z) (x : ℝ) (hyx : (y : ℝ) ≤ x) (hxz : x ≤ (z : ℝ)) :
    vMixPMF p hp y z hy (by omega) hyz x hyx hxz ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 0 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by simp)]
  rw [toReal_vMixPMF, toReal_uniformIicPMF, toReal_uniformIicPMF]
  have hny : ¬ p - 1 ≤ y := by omega
  have hnz : ¬ p - 1 ≤ z := by omega
  simp [hny, hnz]

private lemma compatibleFin_zero_unif_unif {p : ℕ} (hp : 1 ≤ p) :
    AreCompatibleFin (uniformIicPMF p hp 0 hp)
      (uniformIicPMF p hp (p - 1) (Nat.sub_lt hp zero_lt_one))
      (uniformIicPMF p hp (p - 1) (Nat.sub_lt hp zero_lt_one)) := by
  let uDist := uniformIicPMF p hp (p - 1) (Nat.sub_lt hp zero_lt_one)
  let emb : Fin p → Fin p × Fin p × Fin p := fun u ↦ (⟨0, hp⟩, u, ⟨p - 1 - u.1, by omega⟩)
  let μ : PMF (Fin p × Fin p × Fin p) := uDist.map emb
  refine ⟨μ, p - 1, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · ext s
    dsimp only [μ]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, uniformIicPMF_apply]
    by_cases hs0 : s.1 ≤ 0
    · have hs_eq : s = ⟨0, hp⟩ := Fin.ext (Nat.eq_zero_of_le_zero hs0)
      rw [ite_eq_left hs0]
      trans ∑ a : Fin p, uDist a
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have heq : s = ((fun t : Fin p × Fin p × Fin p ↦ t.1) ∘ emb) a := hs_eq
        rw [ite_eq_left heq]
      · exact ((tsum_fintype _).symm.trans uDist.tsum_coe).trans (by simp)
    · rw [ite_eq_right hs0]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with heq
      · exfalso; have := congrArg Fin.val heq; dsimp [emb] at this; omega
      · rfl
  · dsimp only [μ]
    rw [PMF.map_comp]
    exact uDist.map_id
  · ext s
    dsimp only [μ]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, uniformIicPMF_apply]
    have hslt : s.1 ≤ p - 1 := Nat.le_pred_of_lt s.2
    rw [ite_eq_left hslt]
    let rev : Fin p := ⟨p - 1 - s.1, by omega⟩
    rw [Finset.sum_eq_single rev]
    · have heq : s = ((fun t : Fin p × Fin p × Fin p ↦ t.2.2) ∘ emb) rev :=
        Fin.ext (by dsimp [emb, rev]; omega)
      rw [ite_eq_left heq, uniformIicPMF_apply]
      simp [show rev.1 ≤ p - 1 from Nat.le_pred_of_lt rev.2]
    · intro u _ hu
      have hne : s ≠ ((fun t : Fin p × Fin p × Fin p ↦ t.2.2) ∘ emb) u := fun h ↦ hu (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [emb, rev] at hv ⊢
        have := u.2; have := s.2; omega))
      rw [ite_eq_right hne]
    · intro hc; exact absurd (Finset.mem_univ rev) hc
  · rw [PMF.support_map] at ht
    rcases ht with ⟨u, _, rfl⟩
    dsimp [emb]; omega

end Helpers

/-! ### Part B: Main Theorem (Theorem 4) -/

section MainTheoremProof

private lemma compatibleFin_main_aux : ∀ p : ℕ, 1 ≤ p →
    ∀ (π₁ π₂ π₃ : PMF (Fin p)),
      IsDecreasingFinPMF π₁ → IsDecreasingFinPMF π₂ → IsDecreasingFinPMF π₃ →
      pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1 →
      AreCompatibleFin π₁ π₂ π₃ := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp π₁ π₂ π₃ h₁ h₂ h₃ hexp
    by_cases hp1 : p = 1
    · subst hp1
      let μ : PMF (Fin 1 × Fin 1 × Fin 1) := PMF.pure (0, 0, 0)
      have hpure : ∀ π : PMF (Fin 1), π = PMF.pure 0 := fun π ↦ by
        ext s; fin_cases s
        have hsum := π.tsum_coe; rw [tsum_fintype, Fin.sum_univ_one] at hsum
        simpa using hsum
      refine ⟨μ, 0, ?_, ?_, ?_, fun t ht ↦ ?_⟩
      · rw [PMF.pure_map]; exact (hpure π₁).symm
      · rw [PMF.pure_map]; exact (hpure π₂).symm
      · rw [PMF.pure_map]; exact (hpure π₃).symm
      · rw [PMF.support_pure] at ht; simp [Set.mem_singleton_iff.1 ht]
    · have hp2 : 2 ≤ p := by omega
      have hpred : ∀ (q₁ q₂ q₃ : PMF (Fin (p - 1))),
          IsDecreasingFinPMF q₁ → IsDecreasingFinPMF q₂ → IsDecreasingFinPMF q₃ →
          pmfExpectFin q₁ + pmfExpectFin q₂ + pmfExpectFin q₃ = ((p - 1 : ℕ) : ℝ) - 1 →
          AreCompatibleFin q₁ q₂ q₃ :=
        ih (p - 1) (by omega) (by omega)
      refine compatibleFin_of_uniform_and_vMix hp ?_ ?_ h₁ h₂ h₃ hexp
      · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hsum
        have hexpU : pmfExpectFin (uniformIicPMF p hp x₁ hx₁) +
            pmfExpectFin (uniformIicPMF p hp x₂ hx₂) +
            pmfExpectFin (uniformIicPMF p hp x₃ hx₃) = (p : ℝ) - 1 := by
          simp only [pmfExpectFin_uniformIicPMF]
          have h1 : ((x₁ + x₂ + x₃ : ℕ) : ℝ) = ((2 * (p - 1) : ℕ) : ℝ) := congrArg Nat.cast hsum
          push_cast at h1
          have hp1c : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
          linarith
        have hdec₁ := isDecreasingFinPMF_uniformIicPMF p hp x₁ hx₁
        have hdec₂ := isDecreasingFinPMF_uniformIicPMF p hp x₂ hx₂
        have hdec₃ := isDecreasingFinPMF_uniformIicPMF p hp x₃ hx₃
        by_cases h23 : x₂ < p - 1 ∧ x₃ < p - 1
        · exact compatibleFin_of_pred_of_last_zero hp hpred hdec₁ hdec₂ hdec₃ hexpU
            (uniformIicPMF_last_zero hp h23.1) (uniformIicPMF_last_zero hp h23.2)
        · by_cases h13 : x₁ < p - 1 ∧ x₃ < p - 1
          · exact (compatibleFin_of_pred_of_last_zero hp hpred
              hdec₂ hdec₁ hdec₃ (by linarith)
              (uniformIicPMF_last_zero hp h13.1) (uniformIicPMF_last_zero hp h13.2)).symm₁₂
          · by_cases h12 : x₁ < p - 1 ∧ x₂ < p - 1
            · exact (compatibleFin_of_pred_of_last_zero hp hpred
                hdec₃ hdec₂ hdec₁ (by linarith)
                (uniformIicPMF_last_zero hp h12.2) (uniformIicPMF_last_zero hp h12.1)).symm₁₃
            · have hx1_le : x₁ ≤ p - 1 := Nat.le_pred_of_lt hx₁
              have hx2_le : x₂ ≤ p - 1 := Nat.le_pred_of_lt hx₂
              have hx3_le : x₃ ≤ p - 1 := Nat.le_pred_of_lt hx₃
              rcases (by omega :
                  (x₁ = 0 ∧ x₂ = p - 1 ∧ x₃ = p - 1) ∨
                  (x₂ = 0 ∧ x₁ = p - 1 ∧ x₃ = p - 1) ∨
                  (x₃ = 0 ∧ x₁ = p - 1 ∧ x₂ = p - 1)) with
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact compatibleFin_zero_unif_unif hp
              · exact (compatibleFin_zero_unif_unif hp).symm₁₂
              · exact (compatibleFin_zero_unif_unif hp).symm₁₃
      · intro x₁ x₂ y z hx₁ hx₂ hy hz hlo hhi
        have hyz : y < z := by omega
        let xval : ℝ := ((2 * (p - 1) : ℕ) : ℝ) - x₁ - x₂
        have hloR := cast_le_sub_sub hlo.le
        have hhiR := cast_sub_sub_le hhi.le
        let V := vMixPMF p hp y z hy hz hyz xval hloR hhiR
        have hexpV : pmfExpectFin (uniformIicPMF p hp x₁ hx₁) +
            pmfExpectFin (uniformIicPMF p hp x₂ hx₂) + pmfExpectFin V = (p : ℝ) - 1 := by
          dsimp [V]
          rw [pmfExpectFin_uniformIicPMF, pmfExpectFin_uniformIicPMF, pmfExpectFin_vMixPMF]
          dsimp [xval]
          have hp1c : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
          push_cast; linarith
        have hdec₁ := isDecreasingFinPMF_uniformIicPMF p hp x₁ hx₁
        have hdec₂ := isDecreasingFinPMF_uniformIicPMF p hp x₂ hx₂
        have hdecV := isDecreasingFinPMF_vMixPMF p hp y z hy hz hyz xval hloR hhiR
        by_cases h2z : x₂ < p - 1 ∧ z < p - 1
        · exact compatibleFin_of_pred_of_last_zero hp hpred hdec₁ hdec₂ hdecV hexpV
            (uniformIicPMF_last_zero hp h2z.1)
            (vMixPMF_last_zero hp hy h2z.2 hyz xval hloR hhiR)
        · by_cases h1z : x₁ < p - 1 ∧ z < p - 1
          · exact (compatibleFin_of_pred_of_last_zero hp hpred
              hdec₂ hdec₁ hdecV (by linarith)
              (uniformIicPMF_last_zero hp h1z.1)
              (vMixPMF_last_zero hp hy h1z.2 hyz xval hloR hhiR)).symm₁₂
          · by_cases h12 : x₁ < p - 1 ∧ x₂ < p - 1
            · exact (compatibleFin_of_pred_of_last_zero hp hpred
                hdecV hdec₂ hdec₁ (by linarith)
                (uniformIicPMF_last_zero hp h12.2) (uniformIicPMF_last_zero hp h12.1)).symm₁₃
            · have hz_eq : z = p - 1 := by omega
              subst hz_eq
              have hxy_cases : (x₂ = p - 1 ∧ x₁ + y < p - 1) ∨
                  (x₁ = p - 1 ∧ x₂ + y < p - 1) := by omega
              rcases hxy_cases with ⟨rfl, hsum1⟩ | ⟨rfl, hsum2⟩
              · obtain ⟨μ, hm1, hm2, hm3, hsupp⟩ := compatibleFin_lastcase hp x₁ y hsum1
                have hxval_eq : ((p - 1 : ℕ) : ℝ) - (x₁ : ℝ) =
                    ((2 * (p - 1) : ℕ) : ℝ) - ↑x₁ - ↑(p - 1) := by push_cast; ring
                exact ⟨μ, p - 1, hm1, hm2, by rw [hm3]; simp only [hxval_eq], hsupp⟩
              · obtain ⟨μ, hm1, hm2, hm3, hsupp⟩ := compatibleFin_lastcase hp x₂ y hsum2
                have hxval_eq : ((p - 1 : ℕ) : ℝ) - (x₂ : ℝ) =
                    ((2 * (p - 1) : ℕ) : ℝ) - ↑(p - 1) - ↑x₂ := by push_cast; ring
                exact AreCompatibleFin.symm₁₂
                  ⟨μ, p - 1, hm1, hm2, by rw [hm3]; simp only [hxval_eq], hsupp⟩

/-- **Main Compatibility Theorem** (finite carrier): if `π₁, π₂, π₃` are decreasing distributions
on `Fin p` (`1 ≤ p`) with expectations summing to `p - 1`, then they are compatible (with constant
sum `p - 1`). -/
theorem compatibleFin_main {p : ℕ} (hp : 1 ≤ p) {π₁ π₂ π₃ : PMF (Fin p)}
    (h₁ : IsDecreasingFinPMF π₁) (h₂ : IsDecreasingFinPMF π₂) (h₃ : IsDecreasingFinPMF π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1) :
    AreCompatibleFin π₁ π₂ π₃ :=
  compatibleFin_main_aux p hp π₁ π₂ π₃ h₁ h₂ h₃ hexp

/-- **Main Compatibility Theorem** (explicit sum `p - 1`): variant of `compatibleFin_main`
returning the coupling `μ` with `(t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1` on `μ.support`. -/
theorem exists_coupling_of_isDecreasingFinPMF {p : ℕ} (hp : 1 ≤ p) {π₁ π₂ π₃ : PMF (Fin p)}
    (h₁ : IsDecreasingFinPMF π₁) (h₂ : IsDecreasingFinPMF π₂) (h₃ : IsDecreasingFinPMF π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1) :
    ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = π₁ ∧
      μ.map (fun t ↦ t.2.1) = π₂ ∧
      μ.map (fun t ↦ t.2.2) = π₃ ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1 :=
  exists_coupling_sum_pred_of_areCompatibleFin hp
    (compatibleFin_main hp h₁ h₂ h₃ hexp) hexp

/-- **Main Compatibility Theorem** (`PMF ℕ` carrier): if `π₁, π₂, π₃ : PMF ℕ` are decreasing,
supported on `{0, ..., p - 1}`, and have expectations summing to `p - 1`, then they are
compatible. -/
theorem compatible_nat_main {p : ℕ} {π₁ π₂ π₃ : PMF ℕ}
    (h₁ : IsDecreasingPMF π₁) (h₂ : IsDecreasingPMF π₂) (h₃ : IsDecreasingPMF π₃)
    (hs₁ : IsSupportedBelow p π₁) (hs₂ : IsSupportedBelow p π₂) (hs₃ : IsSupportedBelow p π₃)
    (hexp : pmfExpectNat π₁ + pmfExpectNat π₂ + pmfExpectNat π₃ = (p : ℝ) - 1) :
    AreCompatible π₁ π₂ π₃ := by
  have hp : 1 ≤ p := pos_of_isSupportedBelow hs₁
  have hcFin : AreCompatibleFin (natPMFToFin π₁ hs₁) (natPMFToFin π₂ hs₂) (natPMFToFin π₃ hs₃) :=
    compatibleFin_main hp
      ((isDecreasingFinPMF_natPMFToFin_iff π₁ hs₁).2 h₁)
      ((isDecreasingFinPMF_natPMFToFin_iff π₂ hs₂).2 h₂)
      ((isDecreasingFinPMF_natPMFToFin_iff π₃ hs₃).2 h₃)
      (by simpa only [pmfExpectFin_natPMFToFin] using hexp)
  rw [areCompatibleFin_iff_areCompatible, finPMFToNat_natPMFToFin,
    finPMFToNat_natPMFToFin, finPMFToNat_natPMFToFin] at hcFin
  exact hcFin

end MainTheoremProof

/-! ### Part C: Resolution of the Kleinberg-Sawin-Speyer Conjecture -/

section KleinbergSawinSpeyer

/-- The optimal exponential distribution `optPsiDist p hp` lies in `deltaSet p`. -/
theorem optPsiDist_mem_deltaSet {p : ℕ} (hp : 1 ≤ p) : optPsiDist p hp ∈ deltaSet p := by
  rw [← areCompatibleFin_self_iff_mem_deltaSet hp]
  have hdec := isDecreasingFinPMF_optPsiDist hp
  have hexp : pmfExpectFin (optPsiDist p hp) = ((p : ℝ) - 1) / 3 :=
    (mem_deltaPrimeSet_iff p (optPsiDist p hp)).1 (optPsiDist_mem_deltaPrimeSet hp)
  exact ⟨compatibleFin_main hp hdec hdec hdec (by linarith), hexp⟩

/-- For `p ≥ 2`, the unique maximal-entropy distribution `ψ_ρ` with `E(ψ_ρ) = (p - 1) / 3`
lies in `deltaSet p` (`Δ_p`). -/
theorem psiDist_rhoVal_mem_deltaSet {p : ℕ} (hp2 : 2 ≤ p) :
    psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) ∈ deltaSet p := by
  simpa only [← optPsiDist_eq_of_two_le hp2] using optPsiDist_mem_deltaSet (by omega : 1 ≤ p)

/-- The maximum entropy on `deltaSet p` equals the maximum entropy on `deltaPrimeSet p`:
`λ_p = λ'_p`. -/
theorem lambdaVal_eq_lambdaPrimeVal {p : ℕ} (hp : 1 ≤ p) : lambdaVal p = lambdaPrimeVal p := by
  refine le_antisymm (lambdaVal_le_lambdaPrimeVal hp) ?_
  rw [lambdaPrimeVal_eq_log_thetaVal hp, ← pmfEntropy_optPsiDist hp]
  exact le_csSup (bddAbove_pmfEntropy_deltaSet p)
    ⟨optPsiDist p hp, optPsiDist_mem_deltaSet hp, rfl⟩

/-- **Kleinberg-Sawin-Speyer Conjecture**: `λ_p = log θ_p` for every `p ≥ 1`. -/
theorem lambdaVal_eq_log_thetaVal {p : ℕ} (hp : 1 ≤ p) :
    lambdaVal p = Real.log (thetaVal p) := by
  rw [lambdaVal_eq_lambdaPrimeVal hp, lambdaPrimeVal_eq_log_thetaVal hp]

/-- **Kleinberg-Sawin-Speyer Conjecture** (exponential form): `e^{λ_p} = θ_p` for every
`p ≥ 1`. -/
theorem exp_lambdaVal_eq_thetaVal {p : ℕ} (hp : 1 ≤ p) :
    Real.exp (lambdaVal p) = thetaVal p := by
  rw [lambdaVal_eq_log_thetaVal hp, Real.exp_log (thetaVal_pos hp)]

end KleinbergSawinSpeyer

end Papers.arxiv_1608_05740
