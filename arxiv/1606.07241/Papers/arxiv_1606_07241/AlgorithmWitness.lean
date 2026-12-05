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
# Non-Vacuous End-to-End Instance for the Inflation Algorithm

- **Source correspondence (`arXiv:1606.07241v1`, Section IV, Algorithm 1)**:
  - `nonvacuous_algorithm1_instance`: Concrete non-degenerate `2`-RRH, `2`-MU C-RAN instance
    jointly inhabiting `ValidParams`, `0 < C_l`, global optimality `IsOptimalCon sys phiCon` in
    `\mathscr{P}^{(con)}`, strictly positive priority interference `0 < priorityLevelInterf` and
    strictly positive priority levels `0 < priorityLevel` on both active links, strict objective
    improvement `(runInflationAlgorithm ...).obj < initialUpperBound sys`, and resulting
    `FeasibleRef sys` membership via `runInflationAlgorithm_fromCon_feasibleRef_of_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

private def algWitnessSystem : CRANSystem 2 2 where
  N := fun _ ↦ 2
  h := fun l k ↦
    if l = 0 ∧ k = 0 then EuclideanSpace.single 0 (1 : ℂ)
    else if l = 0 ∧ k = 1 then EuclideanSpace.single 0 ((1 / 5 : ℝ) : ℂ)
    else if l = 1 ∧ k = 0 then EuclideanSpace.single 1 ((1 / 5 : ℝ) : ℂ)
    else EuclideanSpace.single 1 (1 : ℂ)
  PMax := fun _ ↦ 25
  PCir := fun _ ↦ 27
  PSlp := fun _ ↦ 20
  eta := fun _ ↦ 1
  C := fun _ ↦ 1
  sigmaSq := fun _ ↦ 1
  gamma := fun _ ↦ 25 / 26
  zeta := 20

private def algWitnessPhiCon : NetworkConfig algWitnessSystem where
  a := ![1 / 5, 1 / 5]
  b := ![![1 / 5, 0], ![0, 1 / 5]]
  w := fun l k ↦
    if l = 0 ∧ k = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    else if l = 1 ∧ k = 1 then EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    else 0

private lemma alg_forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma alg_pCMS (l : Fin 2) : algWitnessSystem.pCMS l = 7 := by
  rw [CRANSystem.pCMS_def]
  norm_num [algWitnessSystem]

private lemma alg_validParams : algWitnessSystem.ValidParams := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact alg_forall_fin2 _ (by norm_num [algWitnessSystem]) (by norm_num [algWitnessSystem])
  · intro l; rw [alg_pCMS l]; norm_num
  · exact alg_forall_fin2 _ (by norm_num [algWitnessSystem]) (by norm_num [algWitnessSystem])
  · exact alg_forall_fin2 _ (by norm_num [algWitnessSystem]) (by norm_num [algWitnessSystem])
  · exact alg_forall_fin2 _ (by norm_num [algWitnessSystem]) (by norm_num [algWitnessSystem])
  · norm_num [algWitnessSystem]

private lemma alg_hC : ∀ l : Fin 2, 0 < algWitnessSystem.C l :=
  alg_forall_fin2 _ (by decide) (by decide)

private lemma alg_phiCon_des0 : desiredSignal algWitnessSystem algWitnessPhiCon.w 0 = 1 := by
  rw [desiredSignal_def, Fin.sum_univ_two]
  have hw10 : algWitnessPhiCon.w 1 0 = 0 := rfl
  rw [hw10, inner_zero_right, add_zero]
  change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

private lemma alg_phiCon_des1 : desiredSignal algWitnessSystem algWitnessPhiCon.w 1 = 1 := by
  rw [desiredSignal_def, Fin.sum_univ_two]
  have hw01 : algWitnessPhiCon.w 0 1 = 0 := rfl
  rw [hw01, inner_zero_right, zero_add]
  change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 1
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

private lemma alg_phiCon_interf0 :
    interferencePower algWitnessSystem algWitnessPhiCon.w 0 = 1 / 25 := by
  rw [interferencePower_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
  have hw01 : algWitnessPhiCon.w 0 1 = 0 := rfl
  rw [hw01, inner_zero_right, zero_add]
  change ‖inner ℂ (EuclideanSpace.single (1 : Fin 2) ((1 / 5 : ℝ) : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ^ 2 = 1 / 25
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]
  norm_num

private lemma alg_phiCon_interf1 :
    interferencePower algWitnessSystem algWitnessPhiCon.w 1 = 1 / 25 := by
  rw [interferencePower_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
  have hw10 : algWitnessPhiCon.w 1 0 = 0 := rfl
  rw [hw10, inner_zero_right, add_zero]
  change ‖inner ℂ (EuclideanSpace.single (0 : Fin 2) ((1 / 5 : ℝ) : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ ^ 2 = 1 / 25
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]
  norm_num

private lemma alg_phiCon_mem : algWitnessPhiCon ∈ FeasibleCon algWitnessSystem := by
  rw [mem_feasibleCon_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesSOC_def]
    refine ⟨alg_forall_fin2 _ ?_ ?_, alg_forall_fin2 _ ?_ ?_⟩
    · rw [alg_phiCon_des0, alg_phiCon_interf0]
      have h1 : (1 / 25 + algWitnessSystem.sigmaSq 0 : ℝ) = 26 / 25 := by
        norm_num [algWitnessSystem]
      have h2 : algWitnessSystem.gamma 0 = 25 / 26 := rfl
      rw [h1, h2, Complex.one_re, mul_one, one_div, Real.sqrt_div (by norm_num),
        Real.sqrt_div (by norm_num), inv_div]
    · rw [alg_phiCon_des1, alg_phiCon_interf1]
      have h1 : (1 / 25 + algWitnessSystem.sigmaSq 1 : ℝ) = 26 / 25 := by
        norm_num [algWitnessSystem]
      have h2 : algWitnessSystem.gamma 1 = 25 / 26 := rfl
      rw [h1, h2, Complex.one_re, mul_one, one_div, Real.sqrt_div (by norm_num),
        Real.sqrt_div (by norm_num), inv_div]
    · simp [alg_phiCon_des0]
    · simp [alg_phiCon_des1]
  · rw [satisfiesMaxPower_def]
    refine alg_forall_fin2 _ ?_ ?_
    · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
      have h00 : algWitnessPhiCon.w 0 0 =
          EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ) := rfl
      have h01 : algWitnessPhiCon.w 0 1 = 0 := rfl
      rw [h00, h01, norm_zero, zero_pow two_ne_zero, add_zero,
        PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
          (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ)]
      norm_num [algWitnessSystem]
    · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
      have h10 : algWitnessPhiCon.w 1 0 = 0 := rfl
      have h11 : algWitnessPhiCon.w 1 1 =
          EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ) := rfl
      rw [h10, h11, norm_zero, zero_pow two_ne_zero, zero_add,
        PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
          (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ)]
      norm_num [algWitnessSystem]
  · rw [satisfiesFronthaulRef_def]
    refine alg_forall_fin2 _ ?_ ?_ <;>
      · rw [Fin.sum_univ_two]; simp [algWitnessSystem, algWitnessPhiCon]
  · rw [satisfiesBigMPower_def]
    have hsq : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine alg_forall_fin2 _ (alg_forall_fin2 _ ?_ ?_) (alg_forall_fin2 _ ?_ ?_)
    · have hw00 : algWitnessPhiCon.w 0 0 =
          EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ) := rfl
      have hb00 : algWitnessPhiCon.b 0 0 = 1 / 5 := by simp [algWitnessPhiCon]
      have hp0 : algWitnessSystem.PMax 0 = 25 := rfl
      rw [hw00, hb00, hp0, hsq, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ)]
      norm_num
    · have hw01 : algWitnessPhiCon.w 0 1 = 0 := rfl
      have hb01 : algWitnessPhiCon.b 0 1 = 0 := by simp [algWitnessPhiCon]
      rw [hw01, hb01, norm_zero, zero_mul]
    · have hw10 : algWitnessPhiCon.w 1 0 = 0 := rfl
      have hb10 : algWitnessPhiCon.b 1 0 = 0 := by simp [algWitnessPhiCon]
      rw [hw10, hb10, norm_zero, zero_mul]
    · have hw11 : algWitnessPhiCon.w 1 1 =
          EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ) := rfl
      have hb11 : algWitnessPhiCon.b 1 1 = 1 / 5 := by simp [algWitnessPhiCon]
      have hp1 : algWitnessSystem.PMax 1 = 25 := rfl
      rw [hw11, hb11, hp1, hsq, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ)]
      norm_num
  · rw [isRelaxedState_def]
    refine ⟨alg_forall_fin2 _
        (by change (1 / 5 : ℝ) ∈ Set.Icc 0 1; constructor <;> norm_num)
        (by change (1 / 5 : ℝ) ∈ Set.Icc 0 1; constructor <;> norm_num),
      alg_forall_fin2 _
        (alg_forall_fin2 _ (by simp [algWitnessPhiCon]; norm_num) (by simp [algWitnessPhiCon]))
        (alg_forall_fin2 _ (by simp [algWitnessPhiCon]) (by simp [algWitnessPhiCon]; norm_num))⟩

private lemma alg_phiCon_obj : refObjective algWitnessSystem algWitnessPhiCon = 34 / 5 := by
  rw [refObjective_def, networkPowerObjective_def]
  simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
  have ha0 : algWitnessPhiCon.a 0 = 1 / 5 := rfl
  have ha1 : algWitnessPhiCon.a 1 = 1 / 5 := rfl
  have hw00 : algWitnessPhiCon.w 0 0 =
      EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ) := rfl
  have hw11 : algWitnessPhiCon.w 1 1 =
      EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ) := rfl
  have hn00 : ‖algWitnessPhiCon.w 0 0‖ = 1 := by
    rw [hw00, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
      (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ)]
    simp
  have hn11 : ‖algWitnessPhiCon.w 1 1‖ = 1 := by
    rw [hw11, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
      (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ)]
    simp
  have hw01 : algWitnessPhiCon.w 0 1 = 0 := rfl
  have hw10 : algWitnessPhiCon.w 1 0 = 0 := rfl
  have hn01 : ‖algWitnessPhiCon.w 0 1‖ = 0 := by rw [hw01, norm_zero]
  have hn10 : ‖algWitnessPhiCon.w 1 0‖ = 0 := by rw [hw10, norm_zero]
  have hb00 : algWitnessPhiCon.b 0 0 = 1 / 5 := by simp [algWitnessPhiCon]
  have hb01 : algWitnessPhiCon.b 0 1 = 0 := by simp [algWitnessPhiCon]
  have hb10 : algWitnessPhiCon.b 1 0 = 0 := by simp [algWitnessPhiCon]
  have hb11 : algWitnessPhiCon.b 1 1 = 1 / 5 := by simp [algWitnessPhiCon]
  rw [ha0, ha1, hn00, hn01, hn10, hn11, hb00, hb01, hb10, hb11, alg_pCMS 0, alg_pCMS 1]
  simp [algWitnessSystem]
  norm_num

private lemma alg_phiCon_isOptimal : IsOptimalCon algWitnessSystem algWitnessPhiCon := by
  rw [isOptimalCon_def]
  refine ⟨alg_phiCon_mem, fun psi hpsi ↦ ?_⟩
  have hpsi_con := (mem_feasibleCon_iff algWitnessSystem psi).mp hpsi
  have hsinr := satisfiesSINR_of_satisfiesSOC algWitnessSystem alg_validParams.hgamma
    alg_validParams.hsigma hpsi_con.1
  have hfront := (satisfiesFronthaulRef_def algWitnessSystem psi).mp hpsi_con.2.2.1
  have hbigM := (satisfiesBigMPower_def algWitnessSystem psi).mp hpsi_con.2.2.2.1
  set u0 : ℝ := ‖psi.w 0 0‖
  set u1 : ℝ := ‖psi.w 1 1‖
  set v0 : ℝ := ‖psi.w 0 1‖
  set v1 : ℝ := ‖psi.w 1 0‖
  have hu0_nn : 0 ≤ u0 := norm_nonneg _
  have hu1_nn : 0 ≤ u1 := norm_nonneg _
  have hv0_nn : 0 ≤ v0 := norm_nonneg _
  have hv1_nn : 0 ≤ v1 := norm_nonneg _
  have hsqrt25 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb00 : u0 / 5 ≤ psi.b 0 0 := by
    have hm := hbigM 0 0; have hp : algWitnessSystem.PMax 0 = 25 := rfl
    rw [hp, hsqrt25] at hm; linarith only [hm]
  have hb01 : v0 / 5 ≤ psi.b 0 1 := by
    have hm := hbigM 0 1; have hp : algWitnessSystem.PMax 0 = 25 := rfl
    rw [hp, hsqrt25] at hm; linarith only [hm]
  have hb10 : v1 / 5 ≤ psi.b 1 0 := by
    have hm := hbigM 1 0; have hp : algWitnessSystem.PMax 1 = 25 := rfl
    rw [hp, hsqrt25] at hm; linarith only [hm]
  have hb11 : u1 / 5 ≤ psi.b 1 1 := by
    have hm := hbigM 1 1; have hp : algWitnessSystem.PMax 1 = 25 := rfl
    rw [hp, hsqrt25] at hm; linarith only [hm]
  have ha0 : psi.b 0 0 + psi.b 0 1 ≤ psi.a 0 := by
    have hf := hfront 0; rw [Fin.sum_univ_two] at hf
    have hc : (algWitnessSystem.C 0 : ℝ) = 1 := by simp [algWitnessSystem]
    rw [hc, mul_one] at hf; exact hf
  have ha1 : psi.b 1 0 + psi.b 1 1 ≤ psi.a 1 := by
    have hf := hfront 1; rw [Fin.sum_univ_two] at hf
    have hc : (algWitnessSystem.C 1 : ℝ) = 1 := by simp [algWitnessSystem]
    rw [hc, mul_one] at hf; exact hf
  change refObjective algWitnessSystem algWitnessPhiCon ≤ refObjective algWitnessSystem psi
  rw [alg_phiCon_obj, refObjective_def, networkPowerObjective_def]
  simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
  have hp0 : algWitnessSystem.pCMS 0 = 7 := alg_pCMS 0
  have hp1 : algWitnessSystem.pCMS 1 = 7 := alg_pCMS 1
  have he0 : 1 / algWitnessSystem.eta 0 = 1 := by norm_num [algWitnessSystem]
  have he1 : 1 / algWitnessSystem.eta 1 = 1 := by norm_num [algWitnessSystem]
  have hz : algWitnessSystem.zeta / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 5 := by
    norm_num [algWitnessSystem]
  rw [hp0, hp1, he0, he1, hz]
  have hobj_ge :
      ((12 / 5) * u0 + u0 ^ 2 + (12 / 5) * v1 + v1 ^ 2) +
        ((12 / 5) * u1 + u1 ^ 2 + (12 / 5) * v0 + v0 ^ 2) ≤
        psi.a 0 * 7 + 1 * (‖psi.w 0 0‖ ^ 2 + ‖psi.w 0 1‖ ^ 2) +
          (psi.a 1 * 7 + 1 * (‖psi.w 1 0‖ ^ 2 + ‖psi.w 1 1‖ ^ 2)) +
          5 * (psi.b 0 0 + psi.b 0 1 + (psi.b 1 0 + psi.b 1 1)) := by
    have hsum_b : u0 + u1 + v0 + v1 ≤
        5 * (psi.b 0 0 + psi.b 0 1 + (psi.b 1 0 + psi.b 1 1)) := by
      linarith only [hb00, hb01, hb10, hb11]
    have hsum_a : (7 / 5) * (u0 + u1 + v0 + v1) ≤ 7 * (psi.a 0 + psi.a 1) := by
      linarith only [hsum_b, ha0, ha1]
    have hu0_def : u0 = ‖psi.w 0 0‖ := rfl
    have hu1_def : u1 = ‖psi.w 1 1‖ := rfl
    have hv0_def : v0 = ‖psi.w 0 1‖ := rfl
    have hv1_def : v1 = ‖psi.w 1 0‖ := rfl
    linarith only [hsum_b, hsum_a, hu0_def, hu1_def, hv0_def, hv1_def]
  by_cases hbig : 2 < u0 ∨ 2 < u1 ∨ 2 < v0 ∨ 2 < v1
  · rcases hbig with h | h | h | h
    · nlinarith only [h, hu0_nn, hu1_nn, hv0_nn, hv1_nn, hobj_ge,
        sq_nonneg u0, sq_nonneg u1, sq_nonneg v0, sq_nonneg v1]
    · nlinarith only [h, hu0_nn, hu1_nn, hv0_nn, hv1_nn, hobj_ge,
        sq_nonneg u0, sq_nonneg u1, sq_nonneg v0, sq_nonneg v1]
    · nlinarith only [h, hu0_nn, hu1_nn, hv0_nn, hv1_nn, hobj_ge,
        sq_nonneg u0, sq_nonneg u1, sq_nonneg v0, sq_nonneg v1]
    · nlinarith only [h, hu0_nn, hu1_nn, hv0_nn, hv1_nn, hobj_ge,
        sq_nonneg u0, sq_nonneg u1, sq_nonneg v0, sq_nonneg v1]
  · push Not at hbig
    rcases hbig with ⟨hu0_le, hu1_le, hv0_le, hv1_le⟩
    have hh00_norm : ‖algWitnessSystem.h 0 0‖ = 1 := by
      have hh : algWitnessSystem.h 0 0 =
          EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ) := rfl
      rw [hh, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ)]; simp
    have hh01_norm : ‖algWitnessSystem.h 0 1‖ = 1 / 5 := by
      have hh : algWitnessSystem.h 0 1 =
          EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0))
            ((1 / 5 : ℝ) : ℂ) := rfl
      rw [hh, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) ((1 / 5 : ℝ) : ℂ)]; simp
    have hh10_norm : ‖algWitnessSystem.h 1 0‖ = 1 / 5 := by
      have hh : algWitnessSystem.h 1 0 =
          EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1))
            ((1 / 5 : ℝ) : ℂ) := rfl
      rw [hh, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) ((1 / 5 : ℝ) : ℂ)]; simp
    have hh11_norm : ‖algWitnessSystem.h 1 1‖ = 1 := by
      have hh : algWitnessSystem.h 1 1 =
          EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ) := rfl
      rw [hh, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ)]; simp
    have hdes0_le : ‖desiredSignal algWitnessSystem psi.w 0‖ ≤ u0 + (1 / 5) * v1 := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 0) (psi.w 0 0)
      have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 0) (psi.w 1 0)
      rw [hh00_norm, one_mul] at hc0
      rw [hh10_norm] at hc1
      exact le_trans (norm_add_le _ _) (add_le_add hc0 hc1)
    have hdes1_le : ‖desiredSignal algWitnessSystem psi.w 1‖ ≤ u1 + (1 / 5) * v0 := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 1) (psi.w 0 1)
      have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 1) (psi.w 1 1)
      rw [hh01_norm] at hc0
      rw [hh11_norm, one_mul] at hc1
      have htri := norm_add_le (inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 1))
        (inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1))
      linarith only [htri, hc0, hc1]
    have hinterf0_eq :
        interferencePower algWitnessSystem psi.w 0 =
          ‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 := by
      rw [interferencePower_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton]
    have hinterf1_eq :
        interferencePower algWitnessSystem psi.w 1 =
          ‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 := by
      rw [interferencePower_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [herase, Finset.sum_singleton]
    have hsinr0_mul :
        (25 / 26) * (‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 + 1) ≤
          (u0 + (1 / 5) * v1) ^ 2 := by
      have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 0
      rw [sinr_def, hinterf0_eq] at hk
      have hpos :
          0 < ‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 + algWitnessSystem.sigmaSq 0 := by
        have hsq := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
        have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
        linarith only [hsq, hs]
      have hmul := (le_div_iff₀ hpos).mp hk
      have hsq : ‖desiredSignal algWitnessSystem psi.w 0‖ ^ 2 ≤ (u0 + (1 / 5) * v1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdes0_le 2
      have hg : algWitnessSystem.gamma 0 = 25 / 26 := rfl
      have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
      rw [hg, hs] at hmul
      linarith only [hmul, hsq]
    have hsinr1_mul :
        (25 / 26) * (‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 + 1) ≤
          (u1 + (1 / 5) * v0) ^ 2 := by
      have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 1
      rw [sinr_def, hinterf1_eq] at hk
      have hpos :
          0 < ‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 + algWitnessSystem.sigmaSq 1 := by
        have hsq := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
        have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
        linarith only [hsq, hs]
      have hmul := (le_div_iff₀ hpos).mp hk
      have hsq : ‖desiredSignal algWitnessSystem psi.w 1‖ ^ 2 ≤ (u1 + (1 / 5) * v0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdes1_le 2
      have hg : algWitnessSystem.gamma 1 = 25 / 26 := rfl
      have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
      rw [hg, hs] at hmul
      linarith only [hmul, hsq]
    have hdes0_ge : 24 / 25 ≤ ‖desiredSignal algWitnessSystem psi.w 0‖ := by
      have hsq : 25 / 26 ≤ ‖desiredSignal algWitnessSystem psi.w 0‖ ^ 2 := by
        have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 0
        rw [sinr_def, hinterf0_eq] at hk
        have hpos :
            0 < ‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 + algWitnessSystem.sigmaSq 0 := by
          have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
          have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
          linarith only [hsq0, hs]
        have hmul := (le_div_iff₀ hpos).mp hk
        have hg : algWitnessSystem.gamma 0 = 25 / 26 := rfl
        have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
        rw [hg, hs] at hmul
        have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
        linarith only [hmul, hsq0]
      have hn0 := norm_nonneg (desiredSignal algWitnessSystem psi.w 0)
      nlinarith only [hsq, hn0]
    have hdes1_ge : 24 / 25 ≤ ‖desiredSignal algWitnessSystem psi.w 1‖ := by
      have hsq : 25 / 26 ≤ ‖desiredSignal algWitnessSystem psi.w 1‖ ^ 2 := by
        have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 1
        rw [sinr_def, hinterf1_eq] at hk
        have hpos :
            0 < ‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 + algWitnessSystem.sigmaSq 1 := by
          have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
          have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
          linarith only [hsq0, hs]
        have hmul := (le_div_iff₀ hpos).mp hk
        have hg : algWitnessSystem.gamma 1 = 25 / 26 := rfl
        have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
        rw [hg, hs] at hmul
        have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
        linarith only [hmul, hsq0]
      have hn1 := norm_nonneg (desiredSignal algWitnessSystem psi.w 1)
      nlinarith only [hsq, hn1]
    have hcr10_lower : 24 / 125 - (26 / 25) * v1 ≤ ‖crossResponse algWitnessSystem psi.w 1 0‖ := by
      rw [crossResponse_def, Fin.sum_univ_two]
      have hrev := norm_sub_norm_le (inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0))
        (-inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 0))
      rw [sub_neg_eq_add, norm_neg] at hrev
      have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 1) (psi.w 1 0)
      rw [hh11_norm, one_mul] at hc1
      have h01_norm :
          ‖inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0)‖ =
            (1 / 5) * ‖inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0)‖ := by
        have h1 : inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0) =
            inner ℂ (EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0))
              ((1 / 5 : ℝ) : ℂ)) (psi.w 0 0) := rfl
        have h2 : inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0) =
            inner ℂ (EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0))
              (1 : ℂ)) (psi.w 0 0) := rfl
        rw [h1, h2, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      have hdes_split :
          desiredSignal algWitnessSystem psi.w 0 =
            inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0) +
              inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 0) := by
        rw [desiredSignal_def, Fin.sum_univ_two]
      have hc10 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 0) (psi.w 1 0)
      rw [hh10_norm] at hc10
      have h00_ge :
          ‖desiredSignal algWitnessSystem psi.w 0‖ ≤
            ‖inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0)‖ + (1 / 5) * ‖psi.w 1 0‖ := by
        have htri := norm_add_le (inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0))
          (inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 0))
        rw [hdes_split]; linarith only [htri, hc10]
      have hv1_def : v1 = ‖psi.w 1 0‖ := rfl
      linarith only [hrev, hc1, h00_ge, h01_norm, hdes0_ge, hv1_def]
    have hcr01_lower : 24 / 125 - (26 / 25) * v0 ≤ ‖crossResponse algWitnessSystem psi.w 0 1‖ := by
      rw [crossResponse_def, Fin.sum_univ_two]
      have hrev := norm_sub_norm_le (inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1))
        (-inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 1))
      rw [sub_neg_eq_add, norm_neg, add_comm] at hrev
      have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 0) (psi.w 0 1)
      rw [hh00_norm, one_mul] at hc0
      have h10_norm :
          ‖inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1)‖ =
            (1 / 5) * ‖inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1)‖ := by
        have h1 : inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1) =
            inner ℂ (EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1))
              ((1 / 5 : ℝ) : ℂ)) (psi.w 1 1) := rfl
        have h2 : inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1) =
            inner ℂ (EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1))
              (1 : ℂ)) (psi.w 1 1) := rfl
        rw [h1, h2, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      have hdes_split :
          desiredSignal algWitnessSystem psi.w 1 =
            inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 1) +
              inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1) := by
        rw [desiredSignal_def, Fin.sum_univ_two]
      have hc01 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 1) (psi.w 0 1)
      rw [hh01_norm] at hc01
      have h11_ge :
          ‖desiredSignal algWitnessSystem psi.w 1‖ ≤
            (1 / 5) * ‖psi.w 0 1‖ + ‖inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1)‖ := by
        have htri := norm_add_le (inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 1))
          (inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1))
        rw [hdes_split]; linarith only [htri, hc01]
      have hv0_def : v0 = ‖psi.w 0 1‖ := rfl
      linarith only [hrev, hc0, h11_ge, h10_norm, hdes1_ge, hv0_def]
    have i0_nn := norm_nonneg (crossResponse algWitnessSystem psi.w 0 1)
    have i1_nn := norm_nonneg (crossResponse algWitnessSystem psi.w 1 0)
    set i0 := ‖crossResponse algWitnessSystem psi.w 0 1‖
    set i1 := ‖crossResponse algWitnessSystem psi.w 1 0‖
    have hs0_nn := norm_nonneg (inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0))
    have hs1_nn := norm_nonneg (inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1))
    set s0 := ‖inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0)‖
    set s1 := ‖inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1)‖
    have hs0_le_u0 : s0 ≤ u0 := by
      have hc := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 0) (psi.w 0 0)
      rw [hh00_norm, one_mul] at hc
      exact hc
    have hs1_le_u1 : s1 ≤ u1 := by
      have hc := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 1) (psi.w 1 1)
      rw [hh11_norm, one_mul] at hc
      exact hc
    have hs0_le : s0 ≤ 2 := le_trans hs0_le_u0 hu0_le
    have hs1_le : s1 ≤ 2 := le_trans hs1_le_u1 hu1_le
    have hdes0_le_s : ‖desiredSignal algWitnessSystem psi.w 0‖ ≤ s0 + (1 / 5) * v1 := by
      have htri := norm_add_le (inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0))
        (inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 0))
      have hc10 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 0) (psi.w 1 0)
      rw [hh10_norm] at hc10
      have hsplit : desiredSignal algWitnessSystem psi.w 0 =
          inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0) +
            inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 0) := by
        rw [desiredSignal_def, Fin.sum_univ_two]
      rw [hsplit]
      linarith only [htri, hc10]
    have hdes1_le_s : ‖desiredSignal algWitnessSystem psi.w 1‖ ≤ s1 + (1 / 5) * v0 := by
      have htri := norm_add_le (inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 1))
        (inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1))
      have hc01 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 1) (psi.w 0 1)
      rw [hh01_norm] at hc01
      have hsplit : desiredSignal algWitnessSystem psi.w 1 =
          inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 1) +
            inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1) := by
        rw [desiredSignal_def, Fin.sum_univ_two]
      rw [hsplit]
      linarith only [htri, hc01]
    have hsinr0_s : (25 / 26) * (i0 ^ 2 + 1) ≤ (s0 + (1 / 5) * v1) ^ 2 := by
      have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 0
      dsimp [i0]
      rw [sinr_def, hinterf0_eq] at hk
      have hpos :
          0 < ‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 + algWitnessSystem.sigmaSq 0 := by
        have hsq := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
        have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
        linarith only [hsq, hs]
      have hmul := (le_div_iff₀ hpos).mp hk
      have hsq : ‖desiredSignal algWitnessSystem psi.w 0‖ ^ 2 ≤ (s0 + (1 / 5) * v1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdes0_le_s 2
      have hg : algWitnessSystem.gamma 0 = 25 / 26 := rfl
      have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
      rw [hg, hs] at hmul
      linarith only [hmul, hsq]
    have hsinr1_s : (25 / 26) * (i1 ^ 2 + 1) ≤ (s1 + (1 / 5) * v0) ^ 2 := by
      have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 1
      dsimp [i1]
      rw [sinr_def, hinterf1_eq] at hk
      have hpos :
          0 < ‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 + algWitnessSystem.sigmaSq 1 := by
        have hsq := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
        have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
        linarith only [hsq, hs]
      have hmul := (le_div_iff₀ hpos).mp hk
      have hsq : ‖desiredSignal algWitnessSystem psi.w 1‖ ^ 2 ≤ (s1 + (1 / 5) * v0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdes1_le_s 2
      have hg : algWitnessSystem.gamma 1 = 25 / 26 := rfl
      have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
      rw [hg, hs] at hmul
      linarith only [hmul, hsq]
    have hi0_s : (1 / 5) * s1 - v0 ≤ i0 := by
      dsimp [i0]
      rw [crossResponse_def, Fin.sum_univ_two]
      have hrev := norm_sub_norm_le (inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1))
        (-inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 1))
      rw [sub_neg_eq_add, norm_neg, add_comm] at hrev
      have hc0 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 0))) _ _ _
        (algWitnessSystem.h 0 0) (psi.w 0 1)
      rw [hh00_norm, one_mul] at hc0
      have h10_norm :
          ‖inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1)‖ = (1 / 5) * s1 := by
        dsimp [s1]
        have h1 : inner ℂ (algWitnessSystem.h 1 0) (psi.w 1 1) =
            inner ℂ (EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1))
              ((1 / 5 : ℝ) : ℂ)) (psi.w 1 1) := rfl
        have h2 : inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 1) =
            inner ℂ (EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1))
              (1 : ℂ)) (psi.w 1 1) := rfl
        rw [h1, h2, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      have hv0_def : v0 = ‖psi.w 0 1‖ := rfl
      rw [h10_norm] at hrev
      linarith only [hrev, hc0, hv0_def]
    have hi1_s : (1 / 5) * s0 - v1 ≤ i1 := by
      dsimp [i1]
      rw [crossResponse_def, Fin.sum_univ_two]
      have hrev := norm_sub_norm_le (inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0))
        (-inner ℂ (algWitnessSystem.h 1 1) (psi.w 1 0))
      rw [sub_neg_eq_add, norm_neg] at hrev
      have hc1 := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (algWitnessSystem.N 1))) _ _ _
        (algWitnessSystem.h 1 1) (psi.w 1 0)
      rw [hh11_norm, one_mul] at hc1
      have h01_norm :
          ‖inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0)‖ = (1 / 5) * s0 := by
        dsimp [s0]
        have h1 : inner ℂ (algWitnessSystem.h 0 1) (psi.w 0 0) =
            inner ℂ (EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0))
              ((1 / 5 : ℝ) : ℂ)) (psi.w 0 0) := rfl
        have h2 : inner ℂ (algWitnessSystem.h 0 0) (psi.w 0 0) =
            inner ℂ (EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0))
              (1 : ℂ)) (psi.w 0 0) := rfl
        rw [h1, h2, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      have hv1_def : v1 = ‖psi.w 1 0‖ := rfl
      rw [h01_norm] at hrev
      linarith only [hrev, hc1, hv1_def]
    have hdes0_ge' : 49 / 50 ≤ ‖desiredSignal algWitnessSystem psi.w 0‖ := by
      have hsq : 25 / 26 ≤ ‖desiredSignal algWitnessSystem psi.w 0‖ ^ 2 := by
        have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 0
        rw [sinr_def, hinterf0_eq] at hk
        have hpos :
            0 < ‖crossResponse algWitnessSystem psi.w 0 1‖ ^ 2 + algWitnessSystem.sigmaSq 0 := by
          have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
          have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
          linarith only [hsq0, hs]
        have hmul := (le_div_iff₀ hpos).mp hk
        have hg : algWitnessSystem.gamma 0 = 25 / 26 := rfl
        have hs : algWitnessSystem.sigmaSq 0 = 1 := rfl
        rw [hg, hs] at hmul
        have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 0 1‖
        linarith only [hmul, hsq0]
      have hn0 := norm_nonneg (desiredSignal algWitnessSystem psi.w 0)
      nlinarith only [hsq, hn0]
    have hdes1_ge' : 49 / 50 ≤ ‖desiredSignal algWitnessSystem psi.w 1‖ := by
      have hsq : 25 / 26 ≤ ‖desiredSignal algWitnessSystem psi.w 1‖ ^ 2 := by
        have hk := (satisfiesSINR_def algWitnessSystem psi.w).mp hsinr 1
        rw [sinr_def, hinterf1_eq] at hk
        have hpos :
            0 < ‖crossResponse algWitnessSystem psi.w 1 0‖ ^ 2 + algWitnessSystem.sigmaSq 1 := by
          have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
          have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
          linarith only [hsq0, hs]
        have hmul := (le_div_iff₀ hpos).mp hk
        have hg : algWitnessSystem.gamma 1 = 25 / 26 := rfl
        have hs : algWitnessSystem.sigmaSq 1 = 1 := rfl
        rw [hg, hs] at hmul
        have hsq0 := sq_nonneg ‖crossResponse algWitnessSystem psi.w 1 0‖
        linarith only [hmul, hsq0]
      have hn1 := norm_nonneg (desiredSignal algWitnessSystem psi.w 1)
      nlinarith only [hsq, hn1]
    have hs0_lo : 49 / 50 - (1 / 5) * v1 ≤ s0 := by linarith only [hdes0_ge', hdes0_le_s]
    have hs1_lo : 49 / 50 - (1 / 5) * v0 ≤ s1 := by linarith only [hdes1_ge', hdes1_le_s]
    have hlow :
        34 / 5 ≤
          ((12 / 5) * u0 + u0 ^ 2 + (12 / 5) * v1 + v1 ^ 2) +
            ((12 / 5) * u1 + u1 ^ 2 + (12 / 5) * v0 + v0 ^ 2) := by
      have hobj_s :
          (12 / 5) * (s0 + s1) + s0 ^ 2 + s1 ^ 2 + (12 / 5) * (v0 + v1) + v0 ^ 2 + v1 ^ 2 ≤
            ((12 / 5) * u0 + u0 ^ 2 + (12 / 5) * v1 + v1 ^ 2) +
              ((12 / 5) * u1 + u1 ^ 2 + (12 / 5) * v0 + v0 ^ 2) := by
        nlinarith only [hs0_nn, hs0_le_u0, hs1_nn, hs1_le_u1]
      have hc0v1 : s0 * v1 ≤ v1 + (1 / 2) * (s0 ^ 2 - 2 * s0 + 1) + (1 / 2) * v1 ^ 2 := by
        have hsq : 0 ≤ (s0 - 1 - v1) ^ 2 := sq_nonneg _
        have hid : (s0 - 1 - v1) ^ 2 = s0 ^ 2 - 2 * s0 + 1 - 2 * (s0 * v1) + 2 * v1 + v1 ^ 2 := by
          ring
        linarith only [hsq, hid]
      have hc1v0 : s1 * v0 ≤ v0 + (1 / 2) * (s1 ^ 2 - 2 * s1 + 1) + (1 / 2) * v0 ^ 2 := by
        have hsq : 0 ≤ (s1 - 1 - v0) ^ 2 := sq_nonneg _
        have hid : (s1 - 1 - v0) ^ 2 = s1 ^ 2 - 2 * s1 + 1 - 2 * (s1 * v0) + 2 * v0 + v0 ^ 2 := by
          ring
        linarith only [hsq, hid]
      have hexp0 :
          (s0 + (1 / 5) * v1) ^ 2 = s0 ^ 2 + (2 / 5) * (s0 * v1) + (1 / 25) * v1 ^ 2 := by ring
      have hexp1 :
          (s1 + (1 / 5) * v0) ^ 2 = s1 ^ 2 + (2 / 5) * (s1 * v0) + (1 / 25) * v0 ^ 2 := by ring
      have hlow_s :
          34 / 5 ≤
            (12 / 5) * (s0 + s1) + s0 ^ 2 + s1 ^ 2 + (12 / 5) * (v0 + v1) + v0 ^ 2 + v1 ^ 2 := by
        by_cases hv_large : 47 / 250 ≤ v0 ∨ 47 / 250 ≤ v1
        · have hv_sum : 47 / 250 ≤ v0 + v1 := by
            rcases hv_large with h | h <;> linarith only [h, hv0_nn, hv1_nn]
          have hs0_sq : 2 * s0 - 1 ≤ s0 ^ 2 := by
            have hsq : 0 ≤ (s0 - 1) ^ 2 := sq_nonneg _
            have hid : (s0 - 1) ^ 2 = s0 ^ 2 - 2 * s0 + 1 := by ring
            linarith only [hsq, hid]
          have hs1_sq : 2 * s1 - 1 ≤ s1 ^ 2 := by
            have hsq : 0 ≤ (s1 - 1) ^ 2 := sq_nonneg _
            have hid : (s1 - 1) ^ 2 = s1 ^ 2 - 2 * s1 + 1 := by ring
            linarith only [hsq, hid]
          linarith only [hs0_sq, hs1_sq, hs0_lo, hs1_lo, hv_sum, sq_nonneg v0, sq_nonneg v1]
        · push Not at hv_large
          obtain ⟨hv0_lt, hv1_lt⟩ := hv_large
          have hi0_nonneg : 0 ≤ (1 / 5) * s1 - v0 := by linarith only [hs1_lo, hv0_lt]
          have hi1_nonneg : 0 ≤ (1 / 5) * s0 - v1 := by linarith only [hs0_lo, hv1_lt]
          have hi0_sq : ((1 / 5) * s1 - v0) ^ 2 ≤ i0 ^ 2 := by
            nlinarith only [hi0_s, hi0_nonneg, i0_nn]
          have hi1_sq : ((1 / 5) * s0 - v1) ^ 2 ≤ i1 ^ 2 := by
            nlinarith only [hi1_s, hi1_nonneg, i1_nn]
          have hsq0_r :
              ((1 / 5) * s1 - v0) ^ 2 =
                (1 / 25) * s1 ^ 2 - (2 / 5) * (s1 * v0) + v0 ^ 2 := by ring
          have hsq1_r :
              ((1 / 5) * s0 - v1) ^ 2 =
                (1 / 25) * s0 ^ 2 - (2 / 5) * (s0 * v1) + v1 ^ 2 := by ring
          have heq0 :
              25 - 10 * (s1 * v0) - (52 / 5) * (s0 * v1) - (26 / 25) * v1 ^ 2 ≤
                26 * s0 ^ 2 - s1 ^ 2 := by
            linarith only [hsinr0_s, hexp0, hi0_sq, hsq0_r, sq_nonneg v0]
          have heq1 :
              25 - 10 * (s0 * v1) - (52 / 5) * (s1 * v0) - (26 / 25) * v0 ^ 2 ≤
                26 * s1 ^ 2 - s0 ^ 2 := by
            linarith only [hsinr1_s, hexp1, hi1_sq, hsq1_r, sq_nonneg v1]
          have hs0_gt : 23 / 25 < s0 := by linarith only [hs0_lo, hv1_lt]
          have hs1_gt : 23 / 25 < s1 := by linarith only [hs1_lo, hv0_lt]
          by_cases hs_big : 11 / 10 < s0 ∨ 11 / 10 < s1
          · rcases hs_big with h0 | h1
            · nlinarith only [h0, hs0_gt, hs1_gt, hv0_nn, hv1_nn, sq_nonneg v0, sq_nonneg v1]
            · nlinarith only [h1, hs0_gt, hs1_gt, hv0_nn, hv1_nn, sq_nonneg v0, sq_nonneg v1]
          · push Not at hs_big
            obtain ⟨hs0_cap, hs1_cap⟩ := hs_big
            have hp01 : s0 * v1 ≤ (11 / 10) * v1 := by nlinarith only [hs0_cap, hv1_nn]
            have hp10 : s1 * v0 ≤ (11 / 10) * v0 := by nlinarith only [hs1_cap, hv0_nn]
            set d0 : ℝ := s0 ^ 2 - 1
            set d1 : ℝ := s1 ^ 2 - 1
            have hv0_le5 : v0 ≤ 1 / 5 := by linarith only [hv0_lt]
            have hv1_le5 : v1 ≤ 1 / 5 := by linarith only [hv1_lt]
            have hv0_sq : v0 ^ 2 ≤ (1 / 5) * v0 := by nlinarith only [hv0_nn, hv0_le5]
            have hv1_sq : v1 ^ 2 ≤ (1 / 5) * v1 := by nlinarith only [hv1_nn, hv1_le5]
            have hd_diff0 : -12 * (v0 + v1) ≤ 26 * d0 - d1 := by
              dsimp [d0, d1]
              linarith only [heq0, hp01, hp10, hv0_nn, hv1_nn, hv1_sq]
            have hd_diff1 : -12 * (v0 + v1) ≤ 26 * d1 - d0 := by
              dsimp [d0, d1]
              linarith only [heq1, hp01, hp10, hv0_nn, hv1_nn, hv0_sq]
            have hd_sum : -(24 / 25) * (v0 + v1) ≤ d0 + d1 := by
              linarith only [hd_diff0, hd_diff1]
            have hd0_lo : -(12 / 25) * (v0 + v1) ≤ d0 := by
              linarith only [hd_diff0, hd_diff1]
            have hd1_lo : -(12 / 25) * (v0 + v1) ≤ d1 := by
              linarith only [hd_diff0, hd_diff1]
            have hd0_hi : d0 ≤ 21 / 100 := by
              dsimp [d0]; nlinarith only [hs0_nn, hs0_cap]
            have hd1_hi : d1 ≤ 21 / 100 := by
              dsimp [d1]; nlinarith only [hs1_nn, hs1_cap]
            have hrem0 : (s0 - 1) ^ 2 ≤ d0 ^ 2 := by
              have hfac : 0 ≤ ((s0 + 1) ^ 2 - 1) * (s0 - 1) ^ 2 :=
                mul_nonneg (by nlinarith only [hs0_nn]) (sq_nonneg _)
              have hid : d0 ^ 2 - (s0 - 1) ^ 2 = ((s0 + 1) ^ 2 - 1) * (s0 - 1) ^ 2 := by
                dsimp [d0]; ring
              linarith only [hfac, hid]
            have hrem1 : (s1 - 1) ^ 2 ≤ d1 ^ 2 := by
              have hfac : 0 ≤ ((s1 + 1) ^ 2 - 1) * (s1 - 1) ^ 2 :=
                mul_nonneg (by nlinarith only [hs1_nn]) (sq_nonneg _)
              have hid : d1 ^ 2 - (s1 - 1) ^ 2 = ((s1 + 1) ^ 2 - 1) * (s1 - 1) ^ 2 := by
                dsimp [d1]; ring
              linarith only [hfac, hid]
            have hq0 : -(402 / 625) * (v0 + v1) ≤ (11 / 10) * d0 - (6 / 5) * d0 ^ 2 := by
              by_cases h0 : 0 ≤ d0
              · have hfac : 0 ≤ d0 * (11 / 10 - (6 / 5) * d0) :=
                  mul_nonneg h0 (by linarith only [hd0_hi])
                linarith only [hfac, hv0_nn, hv1_nn]
              · push Not at h0
                have hd0_ge5 : -(1 / 5) ≤ d0 := by linarith only [hd0_lo, hv0_lt, hv1_lt]
                have hfac : 0 ≤ (d0 + 1 / 5) * (-d0) :=
                  mul_nonneg (by linarith only [hd0_ge5]) (by linarith only [h0])
                linarith only [hfac, hd0_lo]
            have hq1 : -(402 / 625) * (v0 + v1) ≤ (11 / 10) * d1 - (6 / 5) * d1 ^ 2 := by
              by_cases h1 : 0 ≤ d1
              · have hfac : 0 ≤ d1 * (11 / 10 - (6 / 5) * d1) :=
                  mul_nonneg h1 (by linarith only [hd1_hi])
                linarith only [hfac, hv0_nn, hv1_nn]
              · push Not at h1
                have hd1_ge5 : -(1 / 5) ≤ d1 := by linarith only [hd1_lo, hv0_lt, hv1_lt]
                have hfac : 0 ≤ (d1 + 1 / 5) * (-d1) :=
                  mul_nonneg (by linarith only [hd1_ge5]) (by linarith only [h1])
                linarith only [hfac, hd1_lo]
            have hid_tot :
                (12 / 5) * (s0 + s1) + s0 ^ 2 + s1 ^ 2 =
                  34 / 5 + (11 / 10) * (d0 + d1) + ((11 / 10) * d0 - (6 / 5) * d0 ^ 2) +
                    ((11 / 10) * d1 - (6 / 5) * d1 ^ 2) + (6 / 5) * (d0 ^ 2 - (s0 - 1) ^ 2) +
                    (6 / 5) * (d1 ^ 2 - (s1 - 1) ^ 2) := by
              dsimp [d0, d1]; ring
            linarith only [hid_tot, hd_sum, hq0, hq1, hrem0, hrem1, hv0_nn, hv1_nn,
              sq_nonneg v0, sq_nonneg v1]
      exact le_trans hlow_s hobj_s
    exact le_trans hlow hobj_ge

private lemma alg_priority_values :
    priorityLevelInterf algWitnessSystem algWitnessPhiCon.w 0 0 = 1 / 25 ∧
      priorityLevelInterf algWitnessSystem algWitnessPhiCon.w 1 1 = 1 / 25 ∧
      priorityLevel algWitnessSystem algWitnessPhiCon.w 0 0 = 25 / 2 ∧
      priorityLevel algWitnessSystem algWitnessPhiCon.w 1 1 = 25 / 2 ∧
      priorityLevel algWitnessSystem algWitnessPhiCon.w 0 1 = 0 ∧
      priorityLevel algWitnessSystem algWitnessPhiCon.w 1 0 = 0 := by
  have hint00 : priorityLevelInterf algWitnessSystem algWitnessPhiCon.w 0 0 = 1 / 25 := by
    rw [priorityLevelInterf_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton]
    change ‖inner ℂ (EuclideanSpace.single (0 : Fin 2) ((1 / 5 : ℝ) : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ ^ 2 = 1 / 25
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]; norm_num
  have hint11 : priorityLevelInterf algWitnessSystem algWitnessPhiCon.w 1 1 = 1 / 25 := by
    rw [priorityLevelInterf_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton]
    change ‖inner ℂ (EuclideanSpace.single (1 : Fin 2) ((1 / 5 : ℝ) : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ^ 2 = 1 / 25
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]; norm_num
  have hcap : (totalFronthaulCapacity algWitnessSystem : ℝ) = 2 := by
    rw [totalFronthaulCapacity_def, Fin.sum_univ_two]
    simp [algWitnessSystem]
  have hs00 : inner ℂ (algWitnessSystem.h 0 0) (algWitnessPhiCon.w 0 0) = 1 := by
    change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hs11 : inner ℂ (algWitnessSystem.h 1 1) (algWitnessPhiCon.w 1 1) = 1 := by
    change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 1
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hs01 : inner ℂ (algWitnessSystem.h 0 1) (algWitnessPhiCon.w 0 1) = 0 := by
    have hw : algWitnessPhiCon.w 0 1 = 0 := rfl
    rw [hw, inner_zero_right]
  have hs10 : inner ℂ (algWitnessSystem.h 1 0) (algWitnessPhiCon.w 1 0) = 0 := by
    have hw : algWitnessPhiCon.w 1 0 = 0 := rfl
    rw [hw, inner_zero_right]
  refine ⟨hint00, hint11, ?_, ?_, ?_, ?_⟩
  · rw [priorityLevel_def, hs00, hint00, hcap]; simp [algWitnessSystem]; norm_num
  · rw [priorityLevel_def, hs11, hint11, hcap]; simp [algWitnessSystem]; norm_num
  · rw [priorityLevel_def, hs01]; simp
  · rw [priorityLevel_def, hs10]; simp

private lemma alg_subproblem_diag_le_26 :
    ∃ v : ℝ,
      exactSubproblemSolver algWitnessSystem ![1, 1] ![![1, 0], ![0, 1]] = some v ∧ v ≤ 26 := by
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have hw_mem : algWitnessPhiCon.w ∈ FeasibleSubproblem algWitnessSystem a b := by
    have hcon := (mem_feasibleCon_iff algWitnessSystem algWitnessPhiCon).mp alg_phiCon_mem
    rw [mem_feasibleSubproblem_iff]
    refine ⟨hcon.1, fun l ↦ ?_, fun l k ↦ ?_⟩
    · fin_cases l
      · have hmax := (satisfiesMaxPower_def algWitnessSystem algWitnessPhiCon.w).mp hcon.2.1 0
        simpa [a] using hmax
      · have hmax := (satisfiesMaxPower_def algWitnessSystem algWitnessPhiCon.w).mp hcon.2.1 1
        simpa [a] using hmax
    · fin_cases l <;> fin_cases k <;> simp [b, algWitnessPhiCon]
  have hne : (FeasibleSubproblem algWitnessSystem a b).Nonempty := ⟨algWitnessPhiCon.w, hw_mem⟩
  have hobj_le : subproblemObjective algWitnessSystem a b algWitnessPhiCon.w ≤ 26 := by
    rw [subproblemObjective_def, refObjective_def, networkPowerObjective_def]
    simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    have ha0 : a 0 = 1 := rfl
    have ha1 : a 1 = 1 := rfl
    have hw00 : algWitnessPhiCon.w 0 0 =
        EuclideanSpace.single (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ) := rfl
    have hw11 : algWitnessPhiCon.w 1 1 =
        EuclideanSpace.single (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ) := rfl
    have hn00 : ‖algWitnessPhiCon.w 0 0‖ = 1 := by
      rw [hw00, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (algWitnessSystem.N 0)) (1 : ℂ)]; simp
    have hn11 : ‖algWitnessPhiCon.w 1 1‖ = 1 := by
      rw [hw11, PiLp.norm_single 2 (fun _ : Fin (algWitnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (algWitnessSystem.N 1)) (1 : ℂ)]; simp
    have hw01 : algWitnessPhiCon.w 0 1 = 0 := rfl
    have hw10 : algWitnessPhiCon.w 1 0 = 0 := rfl
    have hn01 : ‖algWitnessPhiCon.w 0 1‖ = 0 := by rw [hw01, norm_zero]
    have hn10 : ‖algWitnessPhiCon.w 1 0‖ = 0 := by rw [hw10, norm_zero]
    have hb00 : b 0 0 = 1 := rfl
    have hb01 : b 0 1 = 0 := rfl
    have hb10 : b 1 0 = 0 := rfl
    have hb11 : b 1 1 = 1 := rfl
    rw [ha0, ha1, hn00, hn01, hn10, hn11, hb00, hb01, hb10, hb11, alg_pCMS 0, alg_pCMS 1]
    simp [algWitnessSystem]
    norm_num
  obtain ⟨v, hres, _, _, hmin, hv_eq⟩ :=
    exactSubproblemSolver_eq_some_of_nonempty algWitnessSystem hne
  exact ⟨v, hres, le_trans (hv_eq ▸ hmin hw_mem) hobj_le⟩

private lemma alg_subproblem_none_of_unserved (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (k0 : Fin 2) (hb0 : ∀ l : Fin 2, b l k0 = 0) :
    exactSubproblemSolver algWitnessSystem a b = none := by
  apply exactSubproblemSolver_eq_none_of_empty
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hmem := (mem_feasibleSubproblem_iff algWitnessSystem a b w).mp hw
  have hsinr_all := satisfiesSINR_of_satisfiesSOC algWitnessSystem alg_validParams.hgamma
    alg_validParams.hsigma hmem.1
  have hsinr := (satisfiesSINR_def algWitnessSystem w).mp hsinr_all k0
  have hw_zero : ∀ l : Fin 2, w l k0 = 0 := by
    intro l
    have hwl := hmem.2.2 l k0
    rw [hb0 l, zero_smul] at hwl
    exact hwl
  have hdes : desiredSignal algWitnessSystem w k0 = 0 := by
    simp [desiredSignal_def, hw_zero]
  have hsinr0 : sinr algWitnessSystem w k0 = 0 := by
    rw [sinr_def, hdes, norm_zero, sq, zero_mul, zero_div]
  have hgamma : algWitnessSystem.gamma k0 = 25 / 26 := by
    fin_cases k0 <;> rfl
  linarith only [hsinr, hsinr0, hgamma]

/-- Concrete non-vacuous end-to-end instantiation of the inflation algorithm on a `2`-RRH, `2`-MU
C-RAN system: `ValidParams`, `0 < C_l`, `IsOptimalCon sys phiCon`, positive priority interference
and positive priority levels on both active pairs, strict objective improvement below
`initialUpperBound sys`, and a resulting feasible point in `FeasibleRef sys`. -/
theorem nonvacuous_algorithm1_instance :
    ∃ (sys : CRANSystem 2 2) (phiCon : NetworkConfig sys)
      (w : (l : Fin 2) → Fin 2 → EuclideanSpace ℂ (Fin (sys.N l))),
      sys.ValidParams ∧ (∀ l, 0 < sys.C l) ∧ IsOptimalCon sys phiCon ∧
        0 < priorityLevelInterf sys phiCon.w 0 0 ∧
        0 < priorityLevelInterf sys phiCon.w 1 1 ∧
        0 < priorityLevel sys phiCon.w 0 0 ∧
        0 < priorityLevel sys phiCon.w 1 1 ∧
        (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
          (exactSubproblemSolver sys) (initInflationState sys)).obj < initialUpperBound sys ∧
        (⟨(runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).a,
          (runInflationAlgorithm sys (priorityLevel sys phiCon.w)
            (exactSubproblemSolver sys) (initInflationState sys)).b, w⟩ :
            NetworkConfig sys) ∈ FeasibleRef sys := by
  obtain ⟨hi00, hi11, hp00, hp11, hp01, hp10⟩ := alg_priority_values
  let alpha := priorityLevel algWitnessSystem algWitnessPhiCon.w
  let st0 := initInflationState algWitnessSystem
  have hne0 : st0.U.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let p0 := selectMaxPriorityPair alpha st0.U hne0
  have hp0_diag : p0 = (0, 0) ∨ p0 = (1, 1) := by
    have hmax : alpha 0 0 ≤ alpha p0.1 p0.2 :=
      selectMaxPriorityPair_isMax alpha st0.U hne0 (0, 0) (Finset.mem_univ _)
    rcases p0 with ⟨l, k⟩
    fin_cases l <;> fin_cases k
    · exact Or.inl rfl
    · dsimp at hmax; linarith only [hp00, hp01, hmax]
    · dsimp at hmax; linarith only [hp00, hp10, hmax]
    · exact Or.inr rfl
  obtain ⟨v2, hsolve2, hv2_le⟩ := alg_subproblem_diag_le_26
  have hinit_ub : initialUpperBound algWitnessSystem = 84 := by
    rw [initialUpperBound_def, Fin.sum_univ_two, alg_pCMS 0, alg_pCMS 1]
    simp [algWitnessSystem]; norm_num
  have hlt :
      (runInflationAlgorithm algWitnessSystem (priorityLevel algWitnessSystem algWitnessPhiCon.w)
        (exactSubproblemSolver algWitnessSystem) (initInflationState algWitnessSystem)).obj <
        initialUpperBound algWitnessSystem := by
    change
      (runInflationAlgorithm algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0).obj <
        initialUpperBound algWitnessSystem
    rcases hp0_diag with hp0_eq | hp0_eq
    · have hp0' : selectMaxPriorityPair alpha st0.U hne0 = (0, 0) := hp0_eq
      have hsat0 :
          (∑ k : Fin 2, Function.update st0.b 0 (Function.update (st0.b 0) 0 1) 0 k) =
            (algWitnessSystem.C 0 : ℝ) := by
        rw [Fin.sum_univ_two]; simp [st0, algWitnessSystem]
      have hnone0 :
          exactSubproblemSolver algWitnessSystem (Function.update st0.a 0 1)
            (Function.update st0.b 0 (Function.update (st0.b 0) 0 1)) = none := by
        apply alg_subproblem_none_of_unserved _ _ 1
        intro l; fin_cases l <;> simp [st0]
      let st1 := inflationStep algWitnessSystem alpha (exactSubproblemSolver algWitnessSystem) st0
      have hst1_U : st1.U = {(1, 0), (1, 1)} := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext q; fin_cases q <;> decide
      have hst1_a : st1.a = ![1, 0] := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext l; fin_cases l <;> simp [st0]
      have hst1_b : st1.b = ![![1, 0], ![0, 0]] := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext l k; fin_cases l <;> fin_cases k <;> simp [st0]
      have hst1_obj : st1.obj = 84 := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte, hinit_ub]
      have hne1 : st1.U.Nonempty := by rw [hst1_U]; simp
      let p1 := selectMaxPriorityPair alpha st1.U hne1
      have hp1_eq : p1 = (1, 1) := by
        have hp1_mem : p1 ∈ st1.U := selectMaxPriorityPair_mem alpha st1.U hne1
        have hmax : alpha 1 1 ≤ alpha p1.1 p1.2 :=
          selectMaxPriorityPair_isMax alpha st1.U hne1 (1, 1) (by rw [hst1_U]; simp)
        rw [hst1_U] at hp1_mem
        rcases p1 with ⟨l, k⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1_mem
        rcases hp1_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp at hmax; linarith only [hp11, hp10, hmax]
        · rfl
      have hp1' : selectMaxPriorityPair alpha st1.U hne1 = (1, 1) := hp1_eq
      have ha1_upd : Function.update st1.a 1 1 = ![1, 1] := by
        ext l; fin_cases l <;> simp [hst1_a]
      have hb1_upd :
          Function.update st1.b 1 (Function.update (st1.b 1) 1 1) = ![![1, 0], ![0, 1]] := by
        ext l k; fin_cases l <;> fin_cases k <;> simp [hst1_b]
      have hsat1 :
          (∑ k : Fin 2, Function.update st1.b 1 (Function.update (st1.b 1) 1 1) 1 k) =
            (algWitnessSystem.C 1 : ℝ) := by
        rw [hb1_upd, Fin.sum_univ_two]; simp [algWitnessSystem]
      have hnot_gt2 : ¬ (v2 > st1.obj) := by linarith only [hst1_obj, hv2_le]
      let st2 := inflationStep algWitnessSystem alpha (exactSubproblemSolver algWitnessSystem) st1
      have hst2_U : st2.U = ∅ := by
        dsimp [st2]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st1 hne1]
        dsimp only
        simp only [hp1']
        rw [hsat1]
        simp only [↓reduceIte, ha1_upd, hb1_upd, hsolve2, hnot_gt2]
        rw [hst1_U]; ext q; fin_cases q <;> decide
      have hst2_obj : st2.obj = v2 := by
        dsimp [st2]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st1 hne1]
        dsimp only
        simp only [hp1']
        rw [hsat1]
        simp only [↓reduceIte, ha1_upd, hb1_upd, hsolve2, hnot_gt2]
      have hnot2 : ¬ st2.U.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hst2_U
      rw [runInflationAlgorithm_eq_of_nonempty _ _ _ st0 hne0,
        runInflationAlgorithm_eq_of_nonempty _ _ _ st1 hne1,
        runInflationAlgorithm_eq_of_not_nonempty _ _ _ st2 hnot2, hst2_obj, hinit_ub]
      linarith only [hv2_le]
    · have hp0' : selectMaxPriorityPair alpha st0.U hne0 = (1, 1) := hp0_eq
      have hsat0 :
          (∑ k : Fin 2, Function.update st0.b 1 (Function.update (st0.b 1) 1 1) 1 k) =
            (algWitnessSystem.C 1 : ℝ) := by
        rw [Fin.sum_univ_two]; simp [st0, algWitnessSystem]
      have hnone0 :
          exactSubproblemSolver algWitnessSystem (Function.update st0.a 1 1)
            (Function.update st0.b 1 (Function.update (st0.b 1) 1 1)) = none := by
        apply alg_subproblem_none_of_unserved _ _ 0
        intro l; fin_cases l <;> simp [st0]
      let st1 := inflationStep algWitnessSystem alpha (exactSubproblemSolver algWitnessSystem) st0
      have hst1_U : st1.U = {(0, 0), (0, 1)} := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext q; fin_cases q <;> decide
      have hst1_a : st1.a = ![0, 1] := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext l; fin_cases l <;> simp [st0]
      have hst1_b : st1.b = ![![0, 0], ![0, 1]] := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte]
        ext l k; fin_cases l <;> fin_cases k <;> simp [st0]
      have hst1_obj : st1.obj = 84 := by
        dsimp [st1]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st0 hne0]
        dsimp only
        simp only [hp0', hsat0, hnone0, ↓reduceIte, hinit_ub]
      have hne1 : st1.U.Nonempty := by rw [hst1_U]; simp
      let p1 := selectMaxPriorityPair alpha st1.U hne1
      have hp1_eq : p1 = (0, 0) := by
        have hp1_mem : p1 ∈ st1.U := selectMaxPriorityPair_mem alpha st1.U hne1
        have hmax : alpha 0 0 ≤ alpha p1.1 p1.2 :=
          selectMaxPriorityPair_isMax alpha st1.U hne1 (0, 0) (by rw [hst1_U]; simp)
        rw [hst1_U] at hp1_mem
        rcases p1 with ⟨l, k⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1_mem
        rcases hp1_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · dsimp at hmax; linarith only [hp00, hp01, hmax]
      have hp1' : selectMaxPriorityPair alpha st1.U hne1 = (0, 0) := hp1_eq
      have ha1_upd : Function.update st1.a 0 1 = ![1, 1] := by
        ext l; fin_cases l <;> simp [hst1_a]
      have hb1_upd :
          Function.update st1.b 0 (Function.update (st1.b 0) 0 1) = ![![1, 0], ![0, 1]] := by
        ext l k; fin_cases l <;> fin_cases k <;> simp [hst1_b]
      have hsat1 :
          (∑ k : Fin 2, Function.update st1.b 0 (Function.update (st1.b 0) 0 1) 0 k) =
            (algWitnessSystem.C 0 : ℝ) := by
        rw [hb1_upd, Fin.sum_univ_two]; simp [algWitnessSystem]
      have hnot_gt2 : ¬ (v2 > st1.obj) := by linarith only [hst1_obj, hv2_le]
      let st2 := inflationStep algWitnessSystem alpha (exactSubproblemSolver algWitnessSystem) st1
      have hst2_U : st2.U = ∅ := by
        dsimp [st2]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st1 hne1]
        dsimp only
        simp only [hp1']
        rw [hsat1]
        simp only [↓reduceIte, ha1_upd, hb1_upd, hsolve2, hnot_gt2]
        rw [hst1_U]; ext q; fin_cases q <;> decide
      have hst2_obj : st2.obj = v2 := by
        dsimp [st2]
        rw [inflationStep_eq_of_nonempty algWitnessSystem alpha
          (exactSubproblemSolver algWitnessSystem) st1 hne1]
        dsimp only
        simp only [hp1']
        rw [hsat1]
        simp only [↓reduceIte, ha1_upd, hb1_upd, hsolve2, hnot_gt2]
      have hnot2 : ¬ st2.U.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hst2_U
      rw [runInflationAlgorithm_eq_of_nonempty _ _ _ st0 hne0,
        runInflationAlgorithm_eq_of_nonempty _ _ _ st1 hne1,
        runInflationAlgorithm_eq_of_not_nonempty _ _ _ st2 hnot2, hst2_obj, hinit_ub]
      linarith only [hv2_le]
  obtain ⟨w, hmem, _, _⟩ :=
    runInflationAlgorithm_fromCon_feasibleRef_of_lt algWitnessSystem alg_validParams alg_hC
      alg_phiCon_isOptimal hlt
  exact ⟨algWitnessSystem, algWitnessPhiCon, w, alg_validParams, alg_hC, alg_phiCon_isOptimal,
    by rw [hi00]; norm_num, by rw [hi11]; norm_num, by rw [hp00]; norm_num,
    by rw [hp11]; norm_num, hlt, hmem⟩

end Papers.arxiv_1606_07241
