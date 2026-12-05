module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Yu, Ke Wang, Hong Ji, Xi Li, Heli
   Zhang, "Joint User Association and Downlink Beamforming for Green Cloud-RANs with Limited
   Fronthaul", arXiv:1606.07241 (v1), https://arxiv.org/abs/1606.07241. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07241.InflationAlgorithm

/-!
# Counterexample to the Literal SOCP Count Claim for Algorithm 1

- **Source correspondence (`arXiv:1606.07241v1`, Section IV, Algorithm 1)**:
  - `algorithm1_socp_count_counterexample`: Instantiates a genuine `2`-RRH, `4`-MU C-RAN system
    satisfying `ValidParams`, `0 < C_l`, all-active primal feasibility (`∃ phi ∈ FeasiblePri sys,
    ∀ l, phi.a l = 1`, `CRAN.tex:233`), a globally optimal continuous-relaxation solution
    `IsOptimalCon sys phiCon` (`CRAN.tex:326-333`), and strictly positive cross-channel
    interference denominators `0 < priorityLevelInterf sys phiCon.w l k` everywhere
    (`CRAN.tex:340-345`, Eq. (17)), on which Algorithm 1 (`CRAN.tex:357-408`) using
    `priorityLevel sys phiCon.w` executes `8` loop iterations (`9` total SOCPs including
    `\mathscr{P}^{(con)}`), strictly exceeding `\sum_{l \in \mathcal{L}} C_l + 1 = 7`.
- **Formalization notes**:
  - `CRAN.tex:408` states that Algorithm 1 solves `(\sum_{l \in \mathcal{L}} C_l + 1)` SOCP
    problems because an RRH cannot serve any MU once its fronthaul reaches `C_l`. However, when
    a step solves `\mathscr{P}^{(n)}` and reverts (`\hat{F}^{(n)} > \hat{F}^{(n-1)}`), Algorithm 1
    restores `b_{l^*,k^*}^{(n)} = 0`, so RRH `l^*` does not saturate on `C_l` selections and up to
    `L * K` loop iterations can occur (`runInflationAlgorithm_init_steps_le`). See
    `Papers/arxiv_1606_07241/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

private def cexN : Fin 2 → ℕ
  | 0 => 5
  | 1 => 7

private def cexH0 (k : Fin 4) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun m : Fin 5 ↦
    if m.1 = k.1 then ((12 / 5 : ℝ) : ℂ)
    else if m.1 = 4 then (1 : ℂ)
    else 0

private def cexH1 (k : Fin 4) : EuclideanSpace ℂ (Fin 7) :=
  WithLp.toLp 2 fun m : Fin 7 ↦
    if m.1 = k.1 then (1 : ℂ)
    else if m.1 = 4 then if k.1 = 0 ∨ k.1 = 1 then (1 : ℂ) else (-1 : ℂ)
    else if m.1 = 5 then if k.1 = 0 ∨ k.1 = 2 then (1 : ℂ) else (-1 : ℂ)
    else if m.1 = 6 then if k.1 = 0 ∨ k.1 = 3 then (1 : ℂ) else (-1 : ℂ)
    else 0

private def cexH : (l : Fin 2) → Fin 4 → EuclideanSpace ℂ (Fin (cexN l))
  | 0, k => cexH0 k
  | 1, k => cexH1 k

private def cexSystem : CRANSystem 2 4 where
  N := cexN
  h := cexH
  PMax := ![100, 2500]
  PCir := ![101, 199]
  PSlp := ![1, 1]
  eta := ![2, 2]
  C := ![4, 2]
  sigmaSq := fun _ ↦ 1
  gamma := fun _ ↦ (269 / 25) ^ 2
  zeta := 8

private def cexPhiCon : NetworkConfig cexSystem where
  a := ![13 / 50, 2 / 25]
  b := ![![13 / 50, 13 / 50, 13 / 50, 13 / 50], ![1 / 25, 1 / 25, 1 / 25, 1 / 25]]
  w := cexH

private def cexWAlone : (l : Fin 2) → Fin 4 → EuclideanSpace ℂ (Fin (cexSystem.N l))
  | 0, k =>
    EuclideanSpace.single ⟨k.1, by simp [cexSystem, cexN]; omega⟩ ((269 / 60 : ℝ) : ℂ)
  | 1, _ => 0

private def cexPhiAllActive : NetworkConfig cexSystem where
  a := ![1, 1]
  b := ![![1, 1, 1, 1], ![1, 0, 0, 0]]
  w := fun l k ↦
    match l with
    | 0 =>
      EuclideanSpace.single ⟨k.1, by simp [cexSystem, cexN]; omega⟩ ((269 / 60 : ℝ) : ℂ)
    | 1 => if k = 0 then EuclideanSpace.single (0 : Fin 7) (1 : ℂ) else 0

private lemma cex_inner_h0 (i k : Fin 4) :
    inner ℂ (cexH0 i) (cexH0 k) = if i = k then ((169 / 25 : ℝ) : ℂ) else (1 : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k <;> simp [cexH0] <;> norm_num

private lemma cex_inner_h1 (i k : Fin 4) :
    inner ℂ (cexH1 i) (cexH1 k) = if i = k then (4 : ℂ) else (-1 : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]
  fin_cases i <;> fin_cases k <;> simp [cexH1] <;> norm_num

private lemma cex_norm_h0 (k : Fin 4) : ‖cexH0 k‖ = 13 / 5 := by
  have hsq : ‖cexH0 k‖ ^ 2 = (13 / 5 : ℝ) ^ 2 := by
    have hre : RCLike.re (inner ℂ (cexH0 k) (cexH0 k)) = ‖cexH0 k‖ ^ 2 :=
      inner_self_eq_norm_sq (cexH0 k)
    rw [cex_inner_h0 k k] at hre
    simp only [↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re] at hre
    linarith
  nlinarith [norm_nonneg (cexH0 k)]

private lemma cex_norm_h1 (k : Fin 4) : ‖cexH1 k‖ = 2 := by
  have hsq : ‖cexH1 k‖ ^ 2 = (2 : ℝ) ^ 2 := by
    have hre : RCLike.re (inner ℂ (cexH1 k) (cexH1 k)) = ‖cexH1 k‖ ^ 2 :=
      inner_self_eq_norm_sq (cexH1 k)
    rw [cex_inner_h1 k k] at hre
    simp only [↓reduceIte, RCLike.re_to_complex, Complex.re_ofNat] at hre
    linarith
  nlinarith [norm_nonneg (cexH1 k)]

private lemma cex_pCMS : cexSystem.pCMS 0 = 100 ∧ cexSystem.pCMS 1 = 198 := by
  constructor <;> rw [CRANSystem.pCMS_def] <;> norm_num [cexSystem]

private lemma cex_validParams : cexSystem.ValidParams := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; fin_cases l <;> norm_num [cexSystem]
  · intro l; fin_cases l <;> dsimp
    · rw [cex_pCMS.1]; norm_num
    · rw [cex_pCMS.2]; norm_num
  · intro l; fin_cases l <;> norm_num [cexSystem]
  · intro k; fin_cases k <;> norm_num [cexSystem]
  · intro k; fin_cases k <;> norm_num [cexSystem]
  · norm_num [cexSystem]

private lemma cex_hC : ∀ l : Fin 2, 0 < cexSystem.C l := by
  intro l; fin_cases l <;> decide

private lemma cex_phiCon_crossResponse (k i : Fin 4) :
    crossResponse cexSystem cexPhiCon.w k i =
      if k = i then ((269 / 25 : ℝ) : ℂ) else 0 := by
  rw [crossResponse_def, Fin.sum_univ_two]
  change inner ℂ (cexH0 k) (cexH0 i) + inner ℂ (cexH1 k) (cexH1 i) = _
  rw [cex_inner_h0 k i, cex_inner_h1 k i]
  split_ifs
  · norm_cast; norm_num
  · norm_num

private lemma cex_phiCon_des (k : Fin 4) :
    desiredSignal cexSystem cexPhiCon.w k = ((269 / 25 : ℝ) : ℂ) := by
  rw [desiredSignal_def, ← crossResponse_def, cex_phiCon_crossResponse k k]
  simp

private lemma cex_phiCon_interf (k : Fin 4) :
    interferencePower cexSystem cexPhiCon.w k = 0 := by
  rw [interferencePower_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hne : k ≠ i := (Finset.mem_erase.mp hi).1.symm
  rw [cex_phiCon_crossResponse k i, ite_eq_right hne, norm_zero, sq, zero_mul]

private lemma cex_sqrt_100 : Real.sqrt (100 : ℝ) = 10 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cex_sqrt_2500 : Real.sqrt (2500 : ℝ) = 50 := by
  rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cex_sqrt_gamma (k : Fin 4) : Real.sqrt (cexSystem.gamma k) = 269 / 25 := by
  change Real.sqrt ((269 / 25 : ℝ) ^ 2) = 269 / 25
  exact Real.sqrt_sq (by norm_num)

private lemma cex_phiCon_mem : cexPhiCon ∈ FeasibleCon cexSystem := by
  rw [mem_feasibleCon_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesSOC_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [cex_phiCon_des k, cex_phiCon_interf k, cex_sqrt_gamma k]
      have hs : cexSystem.sigmaSq k = 1 := rfl
      rw [hs, Complex.ofReal_re]
      norm_num
    · rw [cex_phiCon_des k, Complex.ofReal_im]
  · rw [satisfiesMaxPower_def]
    intro l
    rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
    fin_cases l
    · change ‖cexH0 0‖ ^ 2 + ‖cexH0 1‖ ^ 2 + ‖cexH0 2‖ ^ 2 + ‖cexH0 3‖ ^ 2 ≤ cexSystem.PMax 0
      rw [cex_norm_h0 0, cex_norm_h0 1, cex_norm_h0 2, cex_norm_h0 3]
      norm_num [cexSystem]
    · change ‖cexH1 0‖ ^ 2 + ‖cexH1 1‖ ^ 2 + ‖cexH1 2‖ ^ 2 + ‖cexH1 3‖ ^ 2 ≤ cexSystem.PMax 1
      rw [cex_norm_h1 0, cex_norm_h1 1, cex_norm_h1 2, cex_norm_h1 3]
      norm_num [cexSystem]
  · rw [satisfiesFronthaulRef_def]
    intro l
    rw [Fin.sum_univ_four]
    fin_cases l <;> norm_num [cexPhiCon, cexSystem]
  · rw [satisfiesBigMPower_def]
    intro l k
    fin_cases l
    · change ‖cexH0 k‖ ≤ cexPhiCon.b 0 k * Real.sqrt (cexSystem.PMax 0)
      have hp : cexSystem.PMax 0 = 100 := rfl
      rw [cex_norm_h0 k, hp, cex_sqrt_100]
      fin_cases k <;> norm_num [cexPhiCon]
    · change ‖cexH1 k‖ ≤ cexPhiCon.b 1 k * Real.sqrt (cexSystem.PMax 1)
      have hp : cexSystem.PMax 1 = 2500 := rfl
      rw [cex_norm_h1 k, hp, cex_sqrt_2500]
      fin_cases k <;> norm_num [cexPhiCon]
  · rw [isRelaxedState_def]
    refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
    · fin_cases l <;> constructor <;> norm_num [cexPhiCon]
    · fin_cases l <;> fin_cases k <;> constructor <;> norm_num [cexPhiCon]

private lemma cex_phiCon_obj : refObjective cexSystem cexPhiCon = 1614 / 25 := by
  rw [refObjective_def, networkPowerObjective_def]
  simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
  rw [cex_pCMS.1, cex_pCMS.2]
  have hn0 : ∀ k : Fin 4, ‖cexPhiCon.w 0 k‖ = 13 / 5 := cex_norm_h0
  have hn1 : ∀ k : Fin 4, ‖cexPhiCon.w 1 k‖ = 2 := cex_norm_h1
  rw [hn0 0, hn0 1, hn0 2, hn0 3, hn1 0, hn1 1, hn1 2, hn1 3]
  norm_num [cexPhiCon, cexSystem]

private lemma cex_phiCon_isOptimal : IsOptimalCon cexSystem cexPhiCon := by
  rw [isOptimalCon_def]
  refine ⟨cex_phiCon_mem, fun psi hpsi ↦ ?_⟩
  have hpsi_con := (mem_feasibleCon_iff cexSystem psi).mp hpsi
  have hsoc := (satisfiesSOC_def cexSystem psi.w).mp hpsi_con.1
  have hfront := (satisfiesFronthaulRef_def cexSystem psi).mp hpsi_con.2.2.1
  have hbigM := (satisfiesBigMPower_def cexSystem psi).mp hpsi_con.2.2.2.1
  have hdes_lb : ∀ k : Fin 4, 269 / 25 ≤ (13 / 5) * ‖psi.w 0 k‖ + 2 * ‖psi.w 1 k‖ := by
    intro k
    have hk := hsoc.1 k
    have hi_nn : 0 ≤ interferencePower cexSystem psi.w k := by
      rw [interferencePower_def]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs : cexSystem.sigmaSq k = 1 := rfl
    have h1_le :
        (1 : ℝ) ≤ Real.sqrt (interferencePower cexSystem psi.w k + cexSystem.sigmaSq k) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hi_nn, hs])
    rw [cex_sqrt_gamma k] at hk
    have hre_ge : 269 / 25 ≤ (desiredSignal cexSystem psi.w k).re := by linarith only [h1_le, hk]
    have hre_le_norm : (desiredSignal cexSystem psi.w k).re ≤ ‖desiredSignal cexSystem psi.w k‖ :=
      Complex.re_le_norm _
    have hnorm_le : ‖desiredSignal cexSystem psi.w k‖ ≤
        (13 / 5) * ‖psi.w 0 k‖ + 2 * ‖psi.w 1 k‖ := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (cexSystem.N 0))) _ _ _
        (cexSystem.h 0 k) (psi.w 0 k)
      have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (cexSystem.N 1))) _ _ _
        (cexSystem.h 1 k) (psi.w 1 k)
      have hh0 : ‖cexSystem.h 0 k‖ = 13 / 5 := cex_norm_h0 k
      have hh1 : ‖cexSystem.h 1 k‖ = 2 := cex_norm_h1 k
      rw [hh0] at hc0
      rw [hh1] at hc1
      exact le_trans (norm_add_le _ _) (add_le_add hc0 hc1)
    linarith only [hre_ge, hre_le_norm, hnorm_le]
  have hb0_lb : ∀ k : Fin 4, ‖psi.w 0 k‖ / 10 ≤ psi.b 0 k := by
    intro k
    have hm := hbigM 0 k
    have hp : cexSystem.PMax 0 = 100 := rfl
    rw [hp, cex_sqrt_100] at hm
    linarith only [hm]
  have hb1_lb : ∀ k : Fin 4, ‖psi.w 1 k‖ / 50 ≤ psi.b 1 k := by
    intro k
    have hm := hbigM 1 k
    have hp : cexSystem.PMax 1 = 2500 := rfl
    rw [hp, cex_sqrt_2500] at hm
    linarith only [hm]
  have ha0_lb : (∑ k : Fin 4, psi.b 0 k) / 4 ≤ psi.a 0 := by
    have hf := hfront 0
    have hc : (cexSystem.C 0 : ℝ) = 4 := by simp [cexSystem]
    rw [hc] at hf
    linarith only [hf]
  have ha1_lb : (∑ k : Fin 4, psi.b 1 k) / 2 ≤ psi.a 1 := by
    have hf := hfront 1
    have hc : (cexSystem.C 1 : ℝ) = 2 := by simp [cexSystem]
    rw [hc] at hf
    linarith only [hf]
  have hterm : ∀ k : Fin 4,
      807 / 50 ≤ (13 / 5) * ‖psi.w 0 k‖ + (1 / 2) * ‖psi.w 0 k‖ ^ 2 +
        2 * ‖psi.w 1 k‖ + (1 / 2) * ‖psi.w 1 k‖ ^ 2 := by
    intro k
    have hsq0 : 0 ≤ (‖psi.w 0 k‖ - 13 / 5) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (‖psi.w 1 k‖ - 2) ^ 2 := sq_nonneg _
    have hdl := hdes_lb k
    linarith only [hsq0, hsq1, hdl]
  have hsum_term :
      1614 / 25 ≤ ∑ k : Fin 4,
        ((13 / 5) * ‖psi.w 0 k‖ + (1 / 2) * ‖psi.w 0 k‖ ^ 2 +
          2 * ‖psi.w 1 k‖ + (1 / 2) * ‖psi.w 1 k‖ ^ 2) := by
    calc
      (1614 / 25 : ℝ) = ∑ _k : Fin 4, (807 / 50 : ℝ) := by norm_num
      _ ≤ ∑ k : Fin 4, ((13 / 5) * ‖psi.w 0 k‖ + (1 / 2) * ‖psi.w 0 k‖ ^ 2 +
            2 * ‖psi.w 1 k‖ + (1 / 2) * ‖psi.w 1 k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
  have hsum_b0 : (∑ k : Fin 4, ‖psi.w 0 k‖) / 10 ≤ ∑ k : Fin 4, psi.b 0 k := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ ↦ hb0_lb k
  have hsum_b1 : (∑ k : Fin 4, ‖psi.w 1 k‖) / 50 ≤ ∑ k : Fin 4, psi.b 1 k := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ ↦ hb1_lb k
  change refObjective cexSystem cexPhiCon ≤ refObjective cexSystem psi
  rw [cex_phiCon_obj, refObjective_def, networkPowerObjective_def, Fin.sum_univ_two,
    Fin.sum_univ_two, rrhTransmitPowerNormSq_def, rrhTransmitPowerNormSq_def,
    cex_pCMS.1, cex_pCMS.2]
  have he0 : 1 / cexSystem.eta 0 = 1 / 2 := by norm_num [cexSystem]
  have he1 : 1 / cexSystem.eta 1 = 1 / 2 := by norm_num [cexSystem]
  have hz : cexSystem.zeta / (((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 1 := by norm_num [cexSystem]
  rw [he0, he1, hz, one_mul]
  have hsplit :
      ∑ k : Fin 4, ((13 / 5) * ‖psi.w 0 k‖ + (1 / 2) * ‖psi.w 0 k‖ ^ 2 +
          2 * ‖psi.w 1 k‖ + (1 / 2) * ‖psi.w 1 k‖ ^ 2) =
        (13 / 5) * (∑ k : Fin 4, ‖psi.w 0 k‖) + (1 / 2) * (∑ k : Fin 4, ‖psi.w 0 k‖ ^ 2) +
          2 * (∑ k : Fin 4, ‖psi.w 1 k‖) + (1 / 2) * (∑ k : Fin 4, ‖psi.w 1 k‖ ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hsum_term
  linarith only [hsum_term, hsum_b0, hsum_b1, ha0_lb, ha1_lb]

private lemma cex_priorityLevelInterf (l : Fin 2) (k : Fin 4) :
    priorityLevelInterf cexSystem cexPhiCon.w l k = 3 := by
  rw [priorityLevelInterf_def]
  fin_cases l
  · fin_cases k <;>
      · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
        change (‖inner ℂ (cexH0 0) (cexH0 _)‖ ^ 2 + ‖inner ℂ (cexH0 1) (cexH0 _)‖ ^ 2 +
            ‖inner ℂ (cexH0 2) (cexH0 _)‖ ^ 2 + ‖inner ℂ (cexH0 3) (cexH0 _)‖ ^ 2) -
          ‖inner ℂ (cexH0 _) (cexH0 _)‖ ^ 2 = 3
        simp only [cex_inner_h0]
        norm_num
  · fin_cases k <;>
      · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
        change (‖inner ℂ (cexH1 0) (cexH1 _)‖ ^ 2 + ‖inner ℂ (cexH1 1) (cexH1 _)‖ ^ 2 +
            ‖inner ℂ (cexH1 2) (cexH1 _)‖ ^ 2 + ‖inner ℂ (cexH1 3) (cexH1 _)‖ ^ 2) -
          ‖inner ℂ (cexH1 _) (cexH1 _)‖ ^ 2 = 3
        simp only [cex_inner_h1]
        norm_num

private lemma cex_priorityLevel_0 (k : Fin 4) :
    priorityLevel cexSystem cexPhiCon.w 0 k = 57122 / 5625 := by
  rw [priorityLevel_def, cex_priorityLevelInterf 0 k, totalFronthaulCapacity_def, Fin.sum_univ_two]
  have hdiag : inner ℂ (cexSystem.h 0 k) (cexPhiCon.w 0 k) = ((169 / 25 : ℝ) : ℂ) := by
    have h0 := cex_inner_h0 k k
    simp only [↓reduceIte] at h0
    exact h0
  rw [hdiag, Complex.norm_real]
  norm_num [cexSystem]

private lemma cex_priorityLevel_1 (k : Fin 4) :
    priorityLevel cexSystem cexPhiCon.w 1 k = 16 / 9 := by
  rw [priorityLevel_def, cex_priorityLevelInterf 1 k, totalFronthaulCapacity_def, Fin.sum_univ_two]
  have hdiag : inner ℂ (cexSystem.h 1 k) (cexPhiCon.w 1 k) = (4 : ℂ) := by
    have h1 := cex_inner_h1 k k
    simp only [↓reduceIte] at h1
    exact h1
  rw [hdiag]
  norm_num [cexSystem]

private lemma cex_inner_h0_single (k j : Fin 4) (c : ℝ) :
    inner ℂ (cexH0 k) (EuclideanSpace.single (⟨j.1, by omega⟩ : Fin 5) (c : ℂ)) =
      if k = j then (((12 / 5) * c : ℝ) : ℂ) else 0 := by
  rw [EuclideanSpace.inner_single_right]
  fin_cases k <;> fin_cases j <;> simp [cexH0, Complex.conj_ofNat] <;> ring

private lemma cex_inner_h1_single0 (k : Fin 4) :
    inner ℂ (cexH1 k) (EuclideanSpace.single (0 : Fin 7) (1 : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.inner_single_right]
  fin_cases k <;> simp [cexH1]

private lemma cex_wAlone_soc : SatisfiesSOC cexSystem cexWAlone := by
  have hcross : ∀ k i : Fin 4,
      crossResponse cexSystem cexWAlone k i = if k = i then ((269 / 25 : ℝ) : ℂ) else 0 := by
    intro k i
    rw [crossResponse_def, Fin.sum_univ_two]
    have hw1 : cexWAlone 1 i = 0 := rfl
    rw [hw1, inner_zero_right, add_zero]
    change inner ℂ (cexH0 k)
      (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin 5) ((269 / 60 : ℝ) : ℂ)) = _
    rw [cex_inner_h0_single k i (269 / 60)]
    split_ifs <;> norm_num
  rw [satisfiesSOC_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hdes : desiredSignal cexSystem cexWAlone k = ((269 / 25 : ℝ) : ℂ) := by
      rw [desiredSignal_def, ← crossResponse_def, hcross k k]; simp
    have hi : interferencePower cexSystem cexWAlone k = 0 := by
      rw [interferencePower_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hcross k i, ite_eq_right (Finset.mem_erase.mp hi).1.symm, norm_zero, sq, zero_mul]
    rw [hdes, hi, cex_sqrt_gamma k]
    have hs : cexSystem.sigmaSq k = 1 := rfl
    rw [hs, Complex.ofReal_re]
    norm_num
  · have hdes : desiredSignal cexSystem cexWAlone k = ((269 / 25 : ℝ) : ℂ) := by
      rw [desiredSignal_def, ← crossResponse_def, hcross k k]; simp
    rw [hdes, Complex.ofReal_im]

private lemma cex_wAlone_maxPower : SatisfiesMaxPower cexSystem cexWAlone := by
  rw [satisfiesMaxPower_def]
  intro l
  rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
  fin_cases l <;> dsimp
  · have hn : ∀ k : Fin 4, ‖cexWAlone 0 k‖ = 269 / 60 := fun k ↦ by
      change ‖EuclideanSpace.single (⟨k.1, by omega⟩ : Fin 5) ((269 / 60 : ℝ) : ℂ)‖ = 269 / 60
      rw [PiLp.norm_single 2 (fun _ : Fin 5 ↦ ℂ) ⟨k.1, by omega⟩ ((269 / 60 : ℝ) : ℂ)]
      norm_num
    rw [hn 0, hn 1, hn 2, hn 3]
    norm_num [cexSystem]
  · change ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 +
        ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 ≤ 2500
    norm_num

private lemma cex_phiAllActive_mem :
    cexPhiAllActive ∈ FeasiblePri cexSystem ∧ ∀ l : Fin 2, cexPhiAllActive.a l = 1 := by
  have hsingle_ne : ∀ {m : ℕ} {i : Fin m} {c : ℂ}, c ≠ 0 →
      (EuclideanSpace.single i c : EuclideanSpace ℂ (Fin m)) ≠ 0 := by
    intro m i c hc h0
    have hn : ‖(EuclideanSpace.single i c : EuclideanSpace ℂ (Fin m))‖ = ‖c‖ :=
      PiLp.norm_single 2 (fun _ : Fin m ↦ ℂ) i c
    rw [h0, norm_zero] at hn
    exact hc (norm_eq_zero.mp hn.symm)
  have hcross : ∀ k i : Fin 4,
      crossResponse cexSystem cexPhiAllActive.w k i =
        if k = i then (if k = 0 then ((294 / 25 : ℝ) : ℂ) else ((269 / 25 : ℝ) : ℂ)) else 0 := by
    intro k i
    rw [crossResponse_def, Fin.sum_univ_two]
    have h0 : inner ℂ (cexSystem.h 0 k) (cexPhiAllActive.w 0 i) =
        if k = i then ((269 / 25 : ℝ) : ℂ) else 0 := by
      change inner ℂ (cexH0 k)
          (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin 5) ((269 / 60 : ℝ) : ℂ)) = _
      rw [cex_inner_h0_single k i (269 / 60)]
      split_ifs <;> norm_num
    have h1 : inner ℂ (cexSystem.h 1 k) (cexPhiAllActive.w 1 i) =
        if i = 0 ∧ k = 0 then (1 : ℂ) else 0 := by
      by_cases hi : i = 0
      · subst hi
        change inner ℂ (cexH1 k) (EuclideanSpace.single (0 : Fin 7) (1 : ℂ)) = _
        rw [cex_inner_h1_single0 k]
        simp
      · have hw1 : cexPhiAllActive.w 1 i = 0 := by dsimp [cexPhiAllActive]; simp [hi]
        rw [hw1, inner_zero_right]
        simp [hi]
    rw [h0, h1]
    fin_cases k <;> fin_cases i <;> norm_num
  have hsoc : SatisfiesSOC cexSystem cexPhiAllActive.w := by
    rw [satisfiesSOC_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hi : interferencePower cexSystem cexPhiAllActive.w k = 0 := by
        rw [interferencePower_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hcross k i, ite_eq_right (Finset.mem_erase.mp hi).1.symm, norm_zero, sq, zero_mul]
      rw [desiredSignal_def, ← crossResponse_def, hcross k k, ite_eq_left rfl, hi,
        cex_sqrt_gamma k]
      have hs : cexSystem.sigmaSq k = 1 := rfl
      rw [hs]
      split_ifs <;> simp only [Complex.ofReal_re] <;> norm_num
    · rw [desiredSignal_def, ← crossResponse_def, hcross k k, ite_eq_left rfl]
      split_ifs <;> simp
  refine ⟨(mem_feasiblePri_iff cexSystem cexPhiAllActive).mpr
    ⟨satisfiesSINR_of_satisfiesSOC cexSystem cex_validParams.hgamma cex_validParams.hsigma hsoc,
      ?_, ?_, ?_, ?_⟩, fun l ↦ by fin_cases l <;> rfl⟩
  · rw [satisfiesMaxPower_def]
    intro l
    rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
    fin_cases l <;> dsimp
    · have hn : ∀ k : Fin 4, ‖cexPhiAllActive.w 0 k‖ = 269 / 60 := fun k ↦ by
        change ‖EuclideanSpace.single (⟨k.1, by omega⟩ : Fin 5) ((269 / 60 : ℝ) : ℂ)‖ = 269 / 60
        rw [PiLp.norm_single 2 (fun _ : Fin 5 ↦ ℂ) ⟨k.1, by omega⟩ ((269 / 60 : ℝ) : ℂ)]
        norm_num
      rw [hn 0, hn 1, hn 2, hn 3]
      norm_num [cexSystem]
    · have hn0 : ‖cexPhiAllActive.w 1 0‖ = 1 := by
        change ‖EuclideanSpace.single (0 : Fin 7) (1 : ℂ)‖ = 1
        rw [PiLp.norm_single 2 (fun _ : Fin 7 ↦ ℂ) (0 : Fin 7) (1 : ℂ)]; simp
      have hnz : ∀ k : Fin 4, k ≠ 0 → cexPhiAllActive.w 1 k = 0 := fun k hk ↦ by
        dsimp [cexPhiAllActive]; simp [hk]
      rw [hn0, hnz 1 (by decide), hnz 2 (by decide), hnz 3 (by decide)]
      norm_num [cexSystem]
  · rw [satisfiesFronthaulPri_def]
    intro l
    rw [Fin.sum_univ_four]
    fin_cases l <;> norm_num [cexPhiAllActive, cexSystem]
  · rw [userAssocLogical1_def]
    refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
    · fin_cases l
      · constructor
        · intro hall; have h0 := hall 0; simp [cexPhiAllActive] at h0
        · intro ha; simp [cexPhiAllActive] at ha
      · constructor
        · intro hall; have h0 := hall 0; simp [cexPhiAllActive] at h0
        · intro ha; simp [cexPhiAllActive] at ha
    · fin_cases l <;> dsimp
      · fin_cases k <;> simp [cexPhiAllActive]
      · fin_cases k
        · dsimp [cexPhiAllActive]
          simp only [one_ne_zero, false_iff]
          exact hsingle_ne one_ne_zero
        · simp [cexPhiAllActive]
        · simp [cexPhiAllActive]
        · simp [cexPhiAllActive]
  · rw [isBinaryState_def]
    refine ⟨fun l ↦ by fin_cases l <;> simp [cexPhiAllActive],
      fun l k ↦ by fin_cases l <;> fin_cases k <;> simp [cexPhiAllActive]⟩

private lemma cex_subproblem_none_of_unserved (a : Fin 2 → ℝ) (b : Fin 2 → Fin 4 → ℝ)
    (k0 : Fin 4) (hb0 : b 0 k0 = 0) (hb1 : b 1 k0 = 0) :
    exactSubproblemSolver cexSystem a b = none := by
  apply exactSubproblemSolver_eq_none_of_empty
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hmem := (mem_feasibleSubproblem_iff cexSystem a b w).mp hw
  have hsinr_all := satisfiesSINR_of_satisfiesSOC cexSystem cex_validParams.hgamma
    cex_validParams.hsigma hmem.1
  have hsinr := (satisfiesSINR_def cexSystem w).mp hsinr_all k0
  have hw0 : w 0 k0 = 0 := by have h := hmem.2.2 0 k0; rw [hb0, zero_smul] at h; exact h
  have hw1 : w 1 k0 = 0 := by have h := hmem.2.2 1 k0; rw [hb1, zero_smul] at h; exact h
  have hdes : desiredSignal cexSystem w k0 = 0 := by
    rw [desiredSignal_def, Fin.sum_univ_two, hw0, hw1, inner_zero_right, inner_zero_right, add_zero]
  have hsinr0 : sinr cexSystem w k0 = 0 := by
    rw [sinr_def, hdes, norm_zero, sq, zero_mul, zero_div]
  have hgamma : cexSystem.gamma k0 = (269 / 25) ^ 2 := rfl
  linarith only [hsinr, hsinr0, hgamma]

private lemma cex_subproblem_served0_le_150 :
    ∃ v4 : ℝ,
      exactSubproblemSolver cexSystem ![1, 0] ![![1, 1, 1, 1], ![0, 0, 0, 0]] = some v4 ∧
        v4 ≤ 150 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![0, 0, 0, 0]]
  have hw_mem : cexWAlone ∈ FeasibleSubproblem cexSystem a b := by
    rw [mem_feasibleSubproblem_iff]
    refine ⟨cex_wAlone_soc, fun l ↦ ?_, fun l k ↦ ?_⟩
    · fin_cases l <;> dsimp
      · have hmax := (satisfiesMaxPower_def cexSystem cexWAlone).mp cex_wAlone_maxPower 0
        simpa [a] using hmax
      · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
        change ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 +
            ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 7))‖ ^ 2 ≤
          a 1 * cexSystem.PMax 1
        simp [a]
    · fin_cases l <;> fin_cases k <;> dsimp <;> simp [b, cexWAlone]
  have hobj_le : subproblemObjective cexSystem a b cexWAlone ≤ 150 := by
    rw [subproblemObjective_def, refObjective_def, networkPowerObjective_def]
    simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
    have hn0 : ∀ k : Fin 4, ‖cexWAlone 0 k‖ = 269 / 60 := fun k ↦ by
      change ‖EuclideanSpace.single (⟨k.1, by omega⟩ : Fin 5) ((269 / 60 : ℝ) : ℂ)‖ = 269 / 60
      rw [PiLp.norm_single 2 (fun _ : Fin 5 ↦ ℂ) ⟨k.1, by omega⟩ ((269 / 60 : ℝ) : ℂ)]
      norm_num
    have hn1 : ∀ k : Fin 4, ‖cexWAlone 1 k‖ = 0 := fun k ↦ by
      have hw : cexWAlone 1 k = 0 := rfl; rw [hw, norm_zero]
    rw [hn0 0, hn0 1, hn0 2, hn0 3, hn1 0, hn1 1, hn1 2, hn1 3, cex_pCMS.1, cex_pCMS.2]
    norm_num [a, b, cexSystem]
  obtain ⟨v4, hres, _, _, hmin, hv_eq⟩ :=
    exactSubproblemSolver_eq_some_of_nonempty cexSystem ⟨cexWAlone, hw_mem⟩
  exact ⟨v4, hres, le_trans (hv_eq ▸ hmin hw_mem) hobj_le⟩

private lemma cex_subproblem_active1_gt_150 (b1 : Fin 4 → ℝ)
    (hb_nn : ∀ k : Fin 4, 0 ≤ b1 k) :
    ∀ v : ℝ,
      exactSubproblemSolver cexSystem ![1, 1] ![![1, 1, 1, 1], b1] = some v → 150 < v := by
  intro v hsome
  have hspec :=
    ((isExactSubproblemSolver_def cexSystem (exactSubproblemSolver cexSystem)).mp
      (exactSubproblemSolver_spec cexSystem)).2 ![1, 1] ![![1, 1, 1, 1], b1] v hsome
  obtain ⟨w, _, _, hval⟩ := hspec
  rw [← hval, subproblemObjective_def, refObjective_def, networkPowerObjective_def]
  simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_four]
  rw [cex_pCMS.1, cex_pCMS.2]
  have hsq : ∀ (l : Fin 2) (k : Fin 4), 0 ≤ ‖w l k‖ ^ 2 := fun _ _ ↦ sq_nonneg _
  have he0 : 1 / cexSystem.eta 0 = 1 / 2 := by norm_num [cexSystem]
  have he1 : 1 / cexSystem.eta 1 = 1 / 2 := by norm_num [cexSystem]
  have hz : cexSystem.zeta / (((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 1 := by norm_num [cexSystem]
  rw [he0, he1, hz]
  have ha0 : (![1, 1] : Fin 2 → ℝ) 0 = 1 := rfl
  have ha1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := rfl
  have hb0_row : (![![1, 1, 1, 1], b1] : Fin 2 → Fin 4 → ℝ) 0 = ![1, 1, 1, 1] := rfl
  have hb1_row : (![![1, 1, 1, 1], b1] : Fin 2 → Fin 4 → ℝ) 1 = b1 := rfl
  rw [ha0, ha1, hb0_row, hb1_row]
  have hm0 : (![1, 1, 1, 1] : Fin 4 → ℝ) 0 = 1 := rfl
  have hm1 : (![1, 1, 1, 1] : Fin 4 → ℝ) 1 = 1 := rfl
  have hm2 : (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 := rfl
  have hm3 : (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  rw [hm0, hm1, hm2, hm3]
  linarith only [hsq 0 0, hsq 0 1, hsq 0 2, hsq 0 3, hsq 1 0, hsq 1 1, hsq 1 2, hsq 1 3,
    hb_nn 0, hb_nn 1, hb_nn 2, hb_nn 3]

private def phaseAState (S : Finset (Fin 4)) (n : ℕ) : InflationState 2 4 where
  U := S.image (fun k ↦ ((0 : Fin 2), k)) ∪ Finset.univ.image (fun k ↦ ((1 : Fin 2), k))
  a := ![if S.card < 4 then 1 else 0, 0]
  b := fun l k ↦ if l = 0 ∧ k ∉ S then 1 else 0
  obj := initialUpperBound cexSystem
  steps := n

private def phaseBState (S : Finset (Fin 4)) (v4 : ℝ) (n : ℕ) : InflationState 2 4 where
  U := S.image (fun k ↦ ((1 : Fin 2), k))
  a := ![1, 0]
  b := ![![1, 1, 1, 1], ![0, 0, 0, 0]]
  obj := v4
  steps := n

private lemma cex_phaseB_run_steps (v4 : ℝ) (hv4 : v4 ≤ 150) :
    ∀ (m : ℕ) (S : Finset (Fin 4)) (n : ℕ), S.card = m →
      (runInflationAlgorithm cexSystem (priorityLevel cexSystem cexPhiCon.w)
        (exactSubproblemSolver cexSystem) (phaseBState S v4 n)).steps = n + m := by
  intro m
  induction m with
  | zero =>
    intro S n hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    have hnot : ¬ (phaseBState S v4 n).U.Nonempty := by simp [phaseBState, hS]
    rw [runInflationAlgorithm_eq_of_not_nonempty _ _ _ _ hnot]
    simp [phaseBState]
  | succ m ih =>
    intro S n hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hU : (phaseBState S v4 n).U.Nonempty := by
      obtain ⟨k, hk⟩ := hSne
      exact ⟨(1, k), Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
    set alpha := priorityLevel cexSystem cexPhiCon.w
    set st := phaseBState S v4 n
    set p := selectMaxPriorityPair alpha st.U hU
    have hp_mem : p ∈ st.U := selectMaxPriorityPair_mem alpha st.U hU
    obtain ⟨kStar, hkStar, hp_eq⟩ := Finset.mem_image.mp hp_mem
    have hp_eq' : p = (1, kStar) := hp_eq.symm
    have hstep :
        inflationStep cexSystem alpha (exactSubproblemSolver cexSystem) st =
          phaseBState (S.erase kStar) v4 (n + 1) := by
      rw [inflationStep_eq_of_nonempty cexSystem alpha (exactSubproblemSolver cexSystem) st hU]
      dsimp only
      have hp' : selectMaxPriorityPair alpha st.U hU = (1, kStar) := hp_eq'
      simp only [hp']
      have ha1 : Function.update st.a 1 1 = ![1, 1] := by
        ext l; fin_cases l <;> simp [st, phaseBState]
      have hb1 :
          Function.update st.b 1 (Function.update (st.b 1) kStar 1) =
            ![![1, 1, 1, 1], Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1] := by
        ext l k; fin_cases l <;> fin_cases k <;> fin_cases kStar <;> simp [st, phaseBState]
      have hnot_sat :
          (∑ k : Fin 4, Function.update st.b 1 (Function.update (st.b 1) kStar 1) 1 k) ≠
            (cexSystem.C 1 : ℝ) := by
        rw [hb1, Fin.sum_univ_four]
        fin_cases kStar <;> norm_num [cexSystem]
      have hU2 :
          (if (∑ k : Fin 4, Function.update st.b 1 (Function.update (st.b 1) kStar 1) 1 k) =
              (cexSystem.C 1 : ℝ) then
            (st.U.erase (1, kStar)).filter (fun q ↦ q.1 ≠ 1)
          else
            st.U.erase (1, kStar)) = (S.erase kStar).image (fun k ↦ ((1 : Fin 2), k)) := by
        simp only [hnot_sat, ↓reduceIte]
        ext ⟨l, k⟩
        simp only [st, phaseBState, Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, k', hk', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          exact ⟨k', ⟨fun h ↦ hne (Prod.ext rfl h), hk'⟩, rfl⟩
        · rintro ⟨k', ⟨hne, hk'⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          exact ⟨fun h ↦ hne (Prod.ext_iff.mp h).2, k', hk', rfl⟩
      rw [hU2, ha1, hb1]
      cases hsolve :
          exactSubproblemSolver cexSystem ![1, 1]
            ![![1, 1, 1, 1], Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1] with
      | none =>
        exfalso
        let bRow := Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1
        have hw_mem : cexWAlone ∈ FeasibleSubproblem cexSystem ![1, 1] ![![1, 1, 1, 1], bRow] := by
          rw [mem_feasibleSubproblem_iff]
          refine ⟨cex_wAlone_soc, fun l ↦ ?_, fun l k ↦ ?_⟩
          · fin_cases l
            · have hmax := (satisfiesMaxPower_def cexSystem cexWAlone).mp cex_wAlone_maxPower 0
              simpa using hmax
            · have hmax := (satisfiesMaxPower_def cexSystem cexWAlone).mp cex_wAlone_maxPower 1
              simpa [cexSystem] using hmax
          · fin_cases l
            · fin_cases k <;> simp [cexWAlone]
            · change (0 : EuclideanSpace ℂ (Fin 7)) = bRow k • (0 : EuclideanSpace ℂ (Fin 7))
              simp
        obtain ⟨v, hs, _⟩ :=
          exactSubproblemSolver_eq_some_of_nonempty cexSystem ⟨cexWAlone, hw_mem⟩
        rw [hsolve] at hs
        simp at hs
      | some v =>
        dsimp only
        have hb_nn : ∀ k : Fin 4, 0 ≤ Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1 k := by
          intro k; fin_cases k <;> fin_cases kStar <;> norm_num
        have hv_gt_150 : 150 < v := cex_subproblem_active1_gt_150 _ hb_nn v hsolve
        have hv_gt : v > st.obj := by
          have ho : st.obj = v4 := rfl
          linarith only [hv_gt_150, hv4, ho]
        simp only [hv_gt, ↓reduceIte]
        have hb2 :
            Function.update
                (![![1, 1, 1, 1], Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1] :
                  Fin 2 → Fin 4 → ℝ)
                1
                (Function.update
                  ((![![1, 1, 1, 1], Function.update (![0, 0, 0, 0] : Fin 4 → ℝ) kStar 1] :
                      Fin 2 → Fin 4 → ℝ) 1)
                  kStar 0) =
              ![![1, 1, 1, 1], ![0, 0, 0, 0]] := by
          ext l k; fin_cases l <;> fin_cases k <;> fin_cases kStar <;> simp
        rw [hb2]
        have hno_one :
            ¬ ∃ k : Fin 4, (![![1, 1, 1, 1], ![0, 0, 0, 0]] : Fin 2 → Fin 4 → ℝ) 1 k = 1 := by
          rintro ⟨k, hk⟩; fin_cases k <;> norm_num at hk
        simp only [hno_one, ↓reduceIte]
        have ha2 : Function.update (![1, 1] : Fin 2 → ℝ) 1 0 = ![1, 0] := by
          ext l; fin_cases l <;> simp
        rw [ha2]
        rfl
    rw [runInflationAlgorithm_eq_of_nonempty _ _ _ st hU, hstep]
    have hcard' : (S.erase kStar).card = m := by
      rw [Finset.card_erase_of_mem hkStar, hcard]; simp
    have hih := ih (S.erase kStar) (n + 1) hcard'
    omega

private lemma cex_phaseA_run_steps (v4 : ℝ)
    (hsolve4 : exactSubproblemSolver cexSystem ![1, 0] ![![1, 1, 1, 1], ![0, 0, 0, 0]] = some v4)
    (hv4 : v4 ≤ 150) :
    ∀ (m : ℕ) (S : Finset (Fin 4)) (n : ℕ), S.card = m + 1 →
      (runInflationAlgorithm cexSystem (priorityLevel cexSystem cexPhiCon.w)
        (exactSubproblemSolver cexSystem) (phaseAState S n)).steps = n + (m + 1) + 4 := by
  have hinit_ub : initialUpperBound cexSystem = 1606 := by
    rw [initialUpperBound_def, Fin.sum_univ_two, cex_pCMS.1, cex_pCMS.2]
    norm_num [cexSystem]
  intro m
  induction m with
  | zero =>
    intro S n hcard
    obtain ⟨kStar, rfl⟩ := Finset.card_eq_one.mp hcard
    set alpha := priorityLevel cexSystem cexPhiCon.w
    set st := phaseAState {kStar} n
    have hU : st.U.Nonempty := ⟨(0, kStar), by simp [st, phaseAState]⟩
    set p := selectMaxPriorityPair alpha st.U hU
    have hp_mem : p ∈ st.U := selectMaxPriorityPair_mem alpha st.U hU
    have hp_max : alpha 0 kStar ≤ alpha p.1 p.2 :=
      selectMaxPriorityPair_isMax alpha st.U hU (0, kStar) (by simp [st, phaseAState])
    have hp_eq : p = (0, kStar) := by
      rcases p with ⟨l, k⟩
      fin_cases l
      · simp only [st, phaseAState, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
          Prod.mk.injEq] at hp_mem
        rcases hp_mem with ⟨k', rfl, _, rfl⟩ | ⟨_, _, h01, _⟩
        · rfl
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h01)
      · dsimp [alpha] at hp_max
        rw [cex_priorityLevel_0 kStar, cex_priorityLevel_1 k] at hp_max
        norm_num at hp_max
    have hstep :
        inflationStep cexSystem alpha (exactSubproblemSolver cexSystem) st =
          phaseBState Finset.univ v4 (n + 1) := by
      rw [inflationStep_eq_of_nonempty cexSystem alpha (exactSubproblemSolver cexSystem) st hU]
      dsimp only
      have hp' : selectMaxPriorityPair alpha st.U hU = (0, kStar) := hp_eq
      simp only [hp']
      have ha1 : Function.update st.a 0 1 = ![1, 0] := by
        ext l; fin_cases l <;> simp [st, phaseAState]
      have hb1 :
          Function.update st.b 0 (Function.update (st.b 0) kStar 1) =
            ![![1, 1, 1, 1], ![0, 0, 0, 0]] := by
        ext l k
        fin_cases l <;> fin_cases k <;> fin_cases kStar <;> simp [st, phaseAState]
      have hsat :
          (∑ k : Fin 4, Function.update st.b 0 (Function.update (st.b 0) kStar 1) 0 k) =
            (cexSystem.C 0 : ℝ) := by
        rw [hb1, Fin.sum_univ_four]; norm_num [cexSystem]
      have hU2 :
          (st.U.erase (0, kStar)).filter (fun q ↦ q.1 ≠ 0) =
            Finset.univ.image (fun k ↦ ((1 : Fin 2), k)) := by
        ext ⟨l, k⟩
        simp only [st, phaseAState, Finset.mem_filter, Finset.mem_erase, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, ⟨k', hk', heq⟩ | ⟨k', heq⟩⟩, hl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact False.elim (hl rfl)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact ⟨k', rfl⟩
        · rintro ⟨k', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          exact ⟨⟨fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (Prod.ext_iff.mp h).1,
            Or.inr ⟨k', rfl⟩⟩, (by decide : (1 : Fin 2) ≠ 0)⟩
      have hnot_gt : ¬ (v4 > st.obj) := by
        have ho : st.obj = initialUpperBound cexSystem := rfl
        linarith only [hv4, hinit_ub, ho]
      rw [hsat]
      simp only [↓reduceIte, ha1, hb1, hsolve4, hnot_gt, hU2]
      rfl
    rw [runInflationAlgorithm_eq_of_nonempty _ _ _ st hU, hstep]
    have hB := cex_phaseB_run_steps v4 hv4 4 Finset.univ (n + 1) (by decide)
    omega
  | succ m ih =>
    intro S n hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k0, hk0⟩ := hSne
    set alpha := priorityLevel cexSystem cexPhiCon.w
    set st := phaseAState S n
    have hU : st.U.Nonempty :=
      ⟨(0, k0), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k0, hk0, rfl⟩)⟩
    set p := selectMaxPriorityPair alpha st.U hU
    have hp_mem : p ∈ st.U := selectMaxPriorityPair_mem alpha st.U hU
    have hp_max : alpha 0 k0 ≤ alpha p.1 p.2 :=
      selectMaxPriorityPair_isMax alpha st.U hU (0, k0)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k0, hk0, rfl⟩))
    have hp_l0 : p.1 = 0 := by
      rcases p with ⟨l, k⟩
      fin_cases l
      · rfl
      · dsimp [alpha] at hp_max
        rw [cex_priorityLevel_0 k0, cex_priorityLevel_1 k] at hp_max
        norm_num at hp_max
    have hp_k_mem : p.2 ∈ S := by
      rcases p with ⟨l, k⟩
      dsimp at hp_l0
      subst hp_l0
      simp only [st, phaseAState, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hp_mem
      rcases hp_mem with ⟨k', hk', _, rfl⟩ | ⟨_, _, h10, _⟩
      · exact hk'
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h10)
    set kStar := p.2
    have hp_eq : p = (0, kStar) := Prod.ext hp_l0 rfl
    have hcard_erase : (S.erase kStar).card = m + 1 := by
      rw [Finset.card_erase_of_mem hp_k_mem, hcard]; simp
    have hstep :
        inflationStep cexSystem alpha (exactSubproblemSolver cexSystem) st =
          phaseAState (S.erase kStar) (n + 1) := by
      rw [inflationStep_eq_of_nonempty cexSystem alpha (exactSubproblemSolver cexSystem) st hU]
      dsimp only
      have hp' : selectMaxPriorityPair alpha st.U hU = (0, kStar) := hp_eq
      simp only [hp']
      have ha1 : Function.update st.a 0 1 = ![if (S.erase kStar).card < 4 then 1 else 0, 0] := by
        have hlt4 : (S.erase kStar).card < 4 := by
          have hle4 : S.card ≤ 4 := by simpa using Finset.card_le_univ S
          omega
        ext l; fin_cases l <;> simp [st, phaseAState, hlt4]
      have hb1 :
          Function.update st.b 0 (Function.update (st.b 0) kStar 1) =
            fun l k ↦ if l = 0 ∧ k ∉ S.erase kStar then 1 else 0 := by
        ext l k
        fin_cases l
        · by_cases hk : k = kStar
          · subst hk; simp [st, phaseAState]
          · simp [st, phaseAState, hk]
        · simp [st, phaseAState]
      obtain ⟨kRem, hkRem⟩ := Finset.card_pos.mp (show 0 < (S.erase kStar).card by omega)
      have hnone :
          exactSubproblemSolver cexSystem (Function.update st.a 0 1)
            (Function.update st.b 0 (Function.update (st.b 0) kStar 1)) = none := by
        rw [hb1]
        exact cex_subproblem_none_of_unserved _ _ kRem (by simp [hkRem]) (by simp)
      have hnot_sat :
          (∑ k : Fin 4, Function.update st.b 0 (Function.update (st.b 0) kStar 1) 0 k) ≠
            (cexSystem.C 0 : ℝ) := by
        rw [hb1]
        have hsum_lt :
            ∑ k : Fin 4, (if (0 : Fin 2) = 0 ∧ k ∉ S.erase kStar then (1 : ℝ) else 0) < 4 := by
          have hle : ∀ k : Fin 4,
              (if (0 : Fin 2) = 0 ∧ k ∉ S.erase kStar then (1 : ℝ) else 0) ≤ 1 := by
            intro k; split_ifs <;> norm_num
          have hlt_rem :
              (if (0 : Fin 2) = 0 ∧ kRem ∉ S.erase kStar then (1 : ℝ) else 0) < 1 := by
            simp [hkRem]
          calc
            ∑ k : Fin 4, (if (0 : Fin 2) = 0 ∧ k ∉ S.erase kStar then (1 : ℝ) else 0)
                < ∑ _k : Fin 4, (1 : ℝ) :=
              Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨kRem, Finset.mem_univ kRem, hlt_rem⟩
            _ = 4 := by norm_num
        have hc0 : (cexSystem.C 0 : ℝ) = 4 := by simp [cexSystem]
        linarith only [hsum_lt, hc0]
      have hU2 :
          (if (∑ k : Fin 4, Function.update st.b 0 (Function.update (st.b 0) kStar 1) 0 k) =
              (cexSystem.C 0 : ℝ) then
            (st.U.erase (0, kStar)).filter (fun q ↦ q.1 ≠ 0)
          else
            st.U.erase (0, kStar)) =
            (S.erase kStar).image (fun k ↦ ((0 : Fin 2), k)) ∪
              Finset.univ.image (fun k ↦ ((1 : Fin 2), k)) := by
        simp only [hnot_sat, ↓reduceIte]
        ext ⟨l, k⟩
        simp only [st, phaseAState, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, ⟨k', hk', heq⟩ | ⟨k', heq⟩⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact Or.inl ⟨k', ⟨fun h ↦ hne (Prod.ext rfl h), hk'⟩, rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact Or.inr ⟨k', rfl⟩
        · rintro (⟨k', ⟨hne, hk'⟩, heq⟩ | ⟨k', heq⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact ⟨fun h ↦ hne (Prod.ext_iff.mp h).2, Or.inl ⟨k', hk', rfl⟩⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
            exact ⟨fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (Prod.ext_iff.mp h).1,
              Or.inr ⟨k', rfl⟩⟩
      rw [ha1, hb1] at hnone
      rw [hU2, ha1, hb1, hnone]
      rfl
    rw [runInflationAlgorithm_eq_of_nonempty _ _ _ st hU, hstep]
    have hih := ih (S.erase kStar) (n + 1) hcard_erase
    omega

/-- Counterexample to the literal complexity bound `steps ≤ (∑_l C_l) + 1`: on a genuine `2`-RRH,
`4`-MU C-RAN system satisfying `ValidParams`, `0 < C_l`, all-active primal feasibility, a globally
optimal continuous-relaxation solution `IsOptimalCon sys phiCon`, and strictly positive priority
interference denominators everywhere, Algorithm 1 using `priorityLevel sys phiCon.w` executes `8`
loop iterations while `(∑_l C_l) + 1 = 7`. -/
theorem algorithm1_socp_count_counterexample :
    ∃ (sys : CRANSystem 2 4) (phiCon : NetworkConfig sys),
      sys.ValidParams ∧ (∀ l, 0 < sys.C l) ∧
        (∃ phi ∈ FeasiblePri sys, ∀ l, phi.a l = 1) ∧
        IsOptimalCon sys phiCon ∧
        (∀ l k, 0 < priorityLevelInterf sys phiCon.w l k) ∧
        (∑ l : Fin 2, sys.C l) + 1 <
          (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).steps := by
  obtain ⟨v4, hsolve4, hv4⟩ := cex_subproblem_served0_le_150
  have hinit_eq : initInflationState cexSystem = phaseAState Finset.univ 0 := by
    ext p
    · rcases p with ⟨l, k⟩
      fin_cases l <;> simp [phaseAState]
    · fin_cases p <;> simp [phaseAState]
    · simp [phaseAState]
    · simp [phaseAState]
    · simp [phaseAState]
  have hsteps :
      (runInflationAlgorithm cexSystem (priorityLevel cexSystem cexPhiCon.w)
        (exactSubproblemSolver cexSystem) (initInflationState cexSystem)).steps = 8 := by
    rw [hinit_eq]
    have h := cex_phaseA_run_steps v4 hsolve4 hv4 3 Finset.univ 0 (by decide)
    omega
  have hcap : (∑ l : Fin 2, cexSystem.C l) + 1 = 7 := by
    rw [Fin.sum_univ_two]; decide
  refine ⟨cexSystem, cexPhiCon, cex_validParams, cex_hC,
    ⟨cexPhiAllActive, cex_phiAllActive_mem.1, cex_phiAllActive_mem.2⟩,
    cex_phiCon_isOptimal, fun l k ↦ by rw [cex_priorityLevelInterf l k]; norm_num, ?_⟩
  rw [hcap, hsteps]
  decide

end Papers.arxiv_1606_07241
end
