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

public import Papers.arxiv_1606_07241.PowerAndSOC

/-!
# Problem Transformation Equivalence, Approximation Bound, and Optimality Witnesses

- **Source correspondence (`arXiv:1606.07241v1`, Section III-B, Appendix A, Appendix B)**:
  - `satisfiesFronthaulRef_of_mem_feasiblePri`, `satisfiesBigMPower_of_mem_feasiblePri`,
    `feasiblePri_sub_feasibleRef_of_satisfiesSOC`, `phaseAlignConfig_mem_feasibleRef`,
    `exists_feasibleRef_of_mem_feasiblePri`: Primal-to-reformulated feasibility up to
    unit-modulus per-user phase alignment (`CRAN.tex:237-258`, `474-480`).
  - `lemma1_optimalRef_mem_feasiblePri`, `lemma1_feasibility`: Feasibility equivalence between
    optimal solutions of `\mathscr{P}^{(pri)}` and `\mathscr{P}^{(ref)}` (`CRAN.tex:265-271`,
    Appendix A `CRAN.tex:474-480`).
  - `theorem1_approximation_gap`: Objective gap `0 ≤ F(\Phi^{(ref)}) - F(\Phi^{(pri)}) ≤ \zeta`
    (`CRAN.tex:273-280`, Appendix B `CRAN.tex:481-500`).
  - `nonvacuous_cran_instance`, `nonvacuous_cran_optimality_instance`: Concrete 2-RRH, 2-MU
    C-RAN instantiation jointly inhabiting `ValidParams`, `FeasiblePri`, `FeasibleRef`,
    `IsOptimalPri`, `IsOptimalRef`, and `IsOptimalCon`.
- **Formalization notes**:
  - `CRAN.tex:269` (Lemma 1) states `\Phi^{(pri)}` is feasible in `\mathscr{P}^{(ref)}`,
    and Appendix A (`CRAN.tex:476`) states the feasible set of `\mathscr{P}^{(pri)}` is a subset
    of that of `\mathscr{P}^{(ref)}`. Both claims fail under complex phase rotations
    `\mathbf{w}_{l,k} \mapsto e^{i\theta_k}\mathbf{w}_{l,k}`, because `\mathscr{P}^{(ref)}`
    fixes `\mathrm{Im}(\sum_l \mathbf{h}_{l,k}^H \mathbf{w}_{l,k}) = 0` and
    `\mathrm{Re}(\sum_l \mathbf{h}_{l,k}^H \mathbf{w}_{l,k}) ≥ 0`. See
    `lemma1_literal_inclusion_counterexample` below and `Papers/arxiv_1606_07241/README.md`
    (`## Formalization Notes`). `lemma1_feasibility` states the corrected claim using
    `phaseAlignConfig`.
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

/-- Any configuration feasible for the primal MINLP satisfies the reformulated fronthaul
capacity constraint `∑_k b_{l,k} ≤ a_l C_l`. -/
theorem satisfiesFronthaulRef_of_mem_feasiblePri {L K : ℕ} (sys : CRANSystem L K)
    {phi : NetworkConfig sys} (hpri : phi ∈ FeasiblePri sys) :
    SatisfiesFronthaulRef sys phi := by
  rcases (mem_feasiblePri_iff sys phi).mp hpri with ⟨_, _, hfront, hlog, hbin⟩
  rw [satisfiesFronthaulRef_def]
  rw [satisfiesFronthaulPri_def] at hfront
  rw [userAssocLogical1_def] at hlog
  rw [isBinaryState_def] at hbin
  intro l
  rcases hbin.1 l with ha0 | ha1
  · have hb0 : ∀ k : Fin K, phi.b l k = 0 := (hlog.1 l).mpr ha0
    have hsum0 : ∑ k : Fin K, phi.b l k = 0 := Finset.sum_eq_zero fun k _ ↦ hb0 k
    simp [ha0, hsum0]
  · simpa [ha1] using hfront l

/-- Any configuration feasible for the primal MINLP satisfies the big-M beamforming-association
coupling `‖w_{l,k}‖ ≤ b_{l,k} √(P_l^{MAX})`. -/
theorem satisfiesBigMPower_of_mem_feasiblePri {L K : ℕ} (sys : CRANSystem L K)
    {phi : NetworkConfig sys} (hpri : phi ∈ FeasiblePri sys) :
    SatisfiesBigMPower sys phi := by
  rcases (mem_feasiblePri_iff sys phi).mp hpri with ⟨_, hmaxp, _, hlog, hbin⟩
  rw [satisfiesBigMPower_def]
  rw [satisfiesMaxPower_def] at hmaxp
  rw [userAssocLogical1_def] at hlog
  rw [isBinaryState_def] at hbin
  intro l k
  rcases hbin.2 l k with hb0 | hb1
  · have hw0 : phi.w l k = 0 := (hlog.2 l k).mp hb0
    simp [hb0, hw0]
  · have hterm_le : ‖phi.w l k‖ ^ 2 ≤ rrhTransmitPowerNormSq phi.w l := by
      rw [rrhTransmitPowerNormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖phi.w l j‖)) (Finset.mem_univ k)
    have hsq_le : ‖phi.w l k‖ ^ 2 ≤ sys.PMax l := le_trans hterm_le (hmaxp l)
    have hsqrt : ‖phi.w l k‖ ≤ Real.sqrt (sys.PMax l) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    simpa [hb1] using hsqrt

/-- Any primal-feasible configuration whose beamformers satisfy the second-order cone QoS
constraints lies directly in the reformulated MI-SOCP feasible set. -/
theorem feasiblePri_sub_feasibleRef_of_satisfiesSOC {L K : ℕ} (sys : CRANSystem L K)
    {phi : NetworkConfig sys} (hpri : phi ∈ FeasiblePri sys) (hsoc : SatisfiesSOC sys phi.w) :
    phi ∈ FeasibleRef sys := by
  rcases (mem_feasiblePri_iff sys phi).mp hpri with ⟨_, hmaxp, _, _, hbin⟩
  rw [mem_feasibleRef_iff]
  exact ⟨hsoc, hmaxp, satisfiesFronthaulRef_of_mem_feasiblePri sys hpri,
    satisfiesBigMPower_of_mem_feasiblePri sys hpri, hbin⟩

/-- Per-user phase alignment maps every primal-feasible configuration into the reformulated
MI-SOCP feasible set while preserving both `networkPowerObjective` and `refObjective`. -/
theorem phaseAlignConfig_mem_feasibleRef {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phi : NetworkConfig sys} (hpri : phi ∈ FeasiblePri sys) :
    phaseAlignConfig phi ∈ FeasibleRef sys ∧
      networkPowerObjective sys (phaseAlignConfig phi) = networkPowerObjective sys phi ∧
      refObjective sys (phaseAlignConfig phi) = refObjective sys phi := by
  rcases (mem_feasiblePri_iff sys phi).mp hpri with ⟨hsinr, hmaxp, _, _, hbin⟩
  have hu : ∀ k : Fin K, ‖phaseAlignUnit sys phi.w k‖ = 1 := norm_phaseAlignUnit sys phi.w
  have hfront0 := satisfiesFronthaulRef_of_mem_feasiblePri sys hpri
  have hbigM0 := satisfiesBigMPower_of_mem_feasiblePri sys hpri
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_feasibleRef_iff, phaseAlignConfig_def]
    refine ⟨?_, ?_, ?_, (satisfiesBigMPower_phaseRotate sys hu phi).mpr hbigM0, ?_⟩
    · rw [phaseRotateConfig_w, ← phaseAlignBeamformers_def]
      exact satisfiesSOC_phaseAlign_of_satisfiesSINR sys hvalid.hgamma hvalid.hsigma hsinr
    · rw [phaseRotateConfig_w]
      exact (satisfiesMaxPower_phaseRotate sys hu phi.w).mpr hmaxp
    · rw [satisfiesFronthaulRef_def] at hfront0 ⊢
      simpa using hfront0
    · rw [isBinaryState_def] at hbin ⊢
      simpa using hbin
  · rw [phaseAlignConfig_def]
    exact networkPowerObjective_phaseRotate sys hu phi
  · rw [phaseAlignConfig_def]
    exact refObjective_phaseRotate sys hu phi

/-- Every primal-feasible configuration admits a phase-aligned representative in the reformulated
MI-SOCP feasible set with identical network power and reformulated objectives. -/
theorem exists_feasibleRef_of_mem_feasiblePri {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phi : NetworkConfig sys} (hpri : phi ∈ FeasiblePri sys) :
    ∃ phi' ∈ FeasibleRef sys,
      networkPowerObjective sys phi' = networkPowerObjective sys phi ∧
        refObjective sys phi' = refObjective sys phi := by
  obtain ⟨hmem, hnet, href⟩ := phaseAlignConfig_mem_feasibleRef sys hvalid hpri
  exact ⟨phaseAlignConfig phi, hmem, hnet, href⟩

private lemma optimalRef_assoc_a_zero_iff {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phiRef : NetworkConfig sys}
    (hopt : IsOptimalRef sys phiRef) (l : Fin L) :
    (∀ k : Fin K, phiRef.b l k = 0) ↔ phiRef.a l = 0 := by
  rcases (isOptimalRef_def sys phiRef).mp hopt with ⟨href, hmin⟩
  rcases (mem_feasibleRef_iff sys phiRef).mp href with ⟨hsoc, hmaxp, hfront, hbigM, hbin⟩
  rw [satisfiesFronthaulRef_def] at hfront
  rw [isBinaryState_def] at hbin
  constructor
  · intro hb_all0
    rcases hbin.1 l with ha0 | ha1
    · exact ha0
    · exfalso
      let phi' : NetworkConfig sys := ⟨Function.update phiRef.a l 0, phiRef.b, phiRef.w⟩
      have hfront' : SatisfiesFronthaulRef sys phi' := by
        rw [satisfiesFronthaulRef_def]
        intro l'
        by_cases hl : l' = l
        · subst hl
          have hsum0 : ∑ k : Fin K, phi'.b l' k = 0 := Finset.sum_eq_zero fun k _ ↦ hb_all0 k
          simp [phi', hsum0]
        · dsimp [phi']
          rw [Function.update_of_ne hl]
          exact hfront l'
      have hbigM' : SatisfiesBigMPower sys phi' := by
        rw [satisfiesBigMPower_def] at hbigM ⊢
        exact hbigM
      have hbin' : IsBinaryState phi' := by
        rw [isBinaryState_def]
        refine ⟨fun l' ↦ ?_, hbin.2⟩
        by_cases hl : l' = l
        · subst hl
          left
          simp [phi']
        · dsimp [phi']
          rw [Function.update_of_ne hl]
          exact hbin.1 l'
      have hmem' : phi' ∈ FeasibleRef sys := by
        rw [mem_feasibleRef_iff]
        exact ⟨hsoc, hmaxp, hfront', hbigM', hbin'⟩
      have hle : refObjective sys phiRef ≤ refObjective sys phi' := hmin hmem'
      rw [refObjective_def, refObjective_def, networkPowerObjective_def,
        networkPowerObjective_def] at hle
      have hsum_diff :
          (∑ l' : Fin L, (phiRef.a l' * sys.pCMS l' +
            (1 / sys.eta l') * rrhTransmitPowerNormSq phiRef.w l')) -
          (∑ l' : Fin L, (phi'.a l' * sys.pCMS l' +
            (1 / sys.eta l') * rrhTransmitPowerNormSq phi'.w l')) =
          ∑ l' : Fin L, (phiRef.a l' - phi'.a l') * sys.pCMS l' := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        dsimp [phi']
        ring
      have hsingle :
          ∑ l' : Fin L, (phiRef.a l' - phi'.a l') * sys.pCMS l' = sys.pCMS l := by
        calc
          ∑ l' : Fin L, (phiRef.a l' - phi'.a l') * sys.pCMS l' =
              (phiRef.a l - phi'.a l) * sys.pCMS l := by
            refine Finset.sum_eq_single l (fun l' _ hl ↦ ?_)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ l)))
            dsimp [phi']
            rw [Function.update_of_ne hl, sub_self, zero_mul]
          _ = sys.pCMS l := by
            simp [phi', ha1]
      dsimp [phi'] at hle hsum_diff hsingle
      linarith [hvalid.hPCMS l]
  · intro ha0
    have hsum_le : ∑ k : Fin K, phiRef.b l k ≤ 0 := by
      simpa [ha0] using hfront l
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ phiRef.b l k := by
      intro k _
      rcases hbin.2 l k with hb0 | hb1
      · linarith
      · linarith
    have hsum_eq : ∑ k : Fin K, phiRef.b l k = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq k (Finset.mem_univ k)

private lemma optimalRef_assoc_b_zero_iff {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phiRef : NetworkConfig sys}
    (hopt : IsOptimalRef sys phiRef) (l : Fin L) (k : Fin K) :
    phiRef.b l k = 0 ↔ phiRef.w l k = 0 := by
  rcases (isOptimalRef_def sys phiRef).mp hopt with ⟨href, hmin⟩
  rcases (mem_feasibleRef_iff sys phiRef).mp href with ⟨hsoc, hmaxp, hfront, hbigM, hbin⟩
  rw [satisfiesBigMPower_def] at hbigM
  rw [isBinaryState_def] at hbin
  constructor
  · intro hb0
    have hnorm_le : ‖phiRef.w l k‖ ≤ 0 := by
      simpa [hb0] using hbigM l k
    exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  · intro hw0
    rcases hbin.2 l k with hb0 | hb1
    · exact hb0
    · exfalso
      let b' : Fin L → Fin K → ℝ := fun l' k' ↦ if l' = l ∧ k' = k then 0 else phiRef.b l' k'
      let phi' : NetworkConfig sys := ⟨phiRef.a, b', phiRef.w⟩
      have hfront' : SatisfiesFronthaulRef sys phi' := by
        rw [satisfiesFronthaulRef_def] at hfront ⊢
        intro l'
        have hsum_le : ∑ k' : Fin K, phi'.b l' k' ≤ ∑ k' : Fin K, phiRef.b l' k' := by
          refine Finset.sum_le_sum fun k' _ ↦ ?_
          dsimp [phi', b']
          split_ifs with hlk
          · rcases hlk with ⟨rfl, rfl⟩
            linarith
          · exact le_rfl
        exact le_trans hsum_le (hfront l')
      have hbigM' : SatisfiesBigMPower sys phi' := by
        rw [satisfiesBigMPower_def]
        intro l' k'
        dsimp [phi', b']
        split_ifs with hlk
        · rcases hlk with ⟨rfl, rfl⟩
          simp [hw0]
        · exact hbigM l' k'
      have hbin' : IsBinaryState phi' := by
        rw [isBinaryState_def]
        refine ⟨hbin.1, fun l' k' ↦ ?_⟩
        dsimp [phi', b']
        split_ifs
        · exact Or.inl rfl
        · exact hbin.2 l' k'
      have hmem' : phi' ∈ FeasibleRef sys := by
        rw [mem_feasibleRef_iff]
        exact ⟨hsoc, hmaxp, hfront', hbigM', hbin'⟩
      have hle : refObjective sys phiRef ≤ refObjective sys phi' := hmin hmem'
      have hsum_b_diff :
          (∑ l' : Fin L, ∑ k' : Fin K, phiRef.b l' k') -
            (∑ l' : Fin L, ∑ k' : Fin K, phi'.b l' k') = 1 := by
        rw [← Finset.sum_sub_distrib]
        have hinner : ∀ l' : Fin L,
            (∑ k' : Fin K, phiRef.b l' k') - (∑ k' : Fin K, phi'.b l' k') =
              if l' = l then 1 else 0 := by
          intro l'
          rw [← Finset.sum_sub_distrib]
          by_cases hl : l' = l
          · subst hl
            simp only [↓reduceIte]
            have hsingle_k :
                ∑ k' : Fin K, (phiRef.b l' k' - phi'.b l' k') =
                  phiRef.b l' k - phi'.b l' k := by
              refine Finset.sum_eq_single k (fun k' _ hk ↦ ?_)
                (fun hnot ↦ False.elim (hnot (Finset.mem_univ k)))
              dsimp [phi', b']
              simp [hk]
            rw [hsingle_k]
            simp [phi', b', hb1]
          · simp only [hl, ↓reduceIte]
            refine Finset.sum_eq_zero fun k' _ ↦ ?_
            dsimp [phi', b']
            simp [hl]
        simp_rw [hinner]
        simp
      have hnet : networkPowerObjective sys phi' = networkPowerObjective sys phiRef := by
        rw [networkPowerObjective_def, networkPowerObjective_def]
      have hdiff :
          refObjective sys phiRef - refObjective sys phi' =
            sys.zeta / ((L : ℝ) * (K : ℝ)) := by
        rw [refObjective_def, refObjective_def, hnet]
        calc
          networkPowerObjective sys phiRef +
              (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l', ∑ k', phiRef.b l' k' -
            (networkPowerObjective sys phiRef +
              (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l', ∑ k', phi'.b l' k') =
            (sys.zeta / ((L : ℝ) * (K : ℝ))) *
              ((∑ l', ∑ k', phiRef.b l' k') - (∑ l', ∑ k', phi'.b l' k')) := by ring
          _ = sys.zeta / ((L : ℝ) * (K : ℝ)) := by rw [hsum_b_diff, mul_one]
      have hpos : 0 < sys.zeta / ((L : ℝ) * (K : ℝ)) := by
        refine div_pos hvalid.hzeta (mul_pos ?_ ?_)
        · exact Nat.cast_pos.mpr hvalid.hL
        · exact Nat.cast_pos.mpr hvalid.hK
      linarith

/-- Any globally optimal solution of the reformulated MI-SOCP belongs to the primal MINLP
feasible set. -/
theorem lemma1_optimalRef_mem_feasiblePri {L K : ℕ} (sys : CRANSystem L K)
    (hvalid : sys.ValidParams) {phiRef : NetworkConfig sys}
    (hopt : IsOptimalRef sys phiRef) :
    phiRef ∈ FeasiblePri sys := by
  rcases (isOptimalRef_def sys phiRef).mp hopt with ⟨href, _⟩
  rcases (mem_feasibleRef_iff sys phiRef).mp href with ⟨hsoc, hmaxp, hfront, _, hbin⟩
  rw [mem_feasiblePri_iff]
  refine ⟨satisfiesSINR_of_satisfiesSOC sys hvalid.hgamma hvalid.hsigma hsoc, hmaxp, ?_, ?_, hbin⟩
  · rw [satisfiesFronthaulPri_def]
    rw [satisfiesFronthaulRef_def] at hfront
    rw [isBinaryState_def] at hbin
    intro l
    have ha_le : phiRef.a l ≤ 1 := by
      rcases hbin.1 l with ha0 | ha1
      · linarith
      · linarith
    have hmul_le : phiRef.a l * (sys.C l : ℝ) ≤ (sys.C l : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg (sys.C l))
    exact le_trans (hfront l) hmul_le
  · rw [userAssocLogical1_def]
    exact ⟨optimalRef_assoc_a_zero_iff sys hvalid hopt, optimalRef_assoc_b_zero_iff sys hvalid hopt⟩

/-- Combined feasibility correspondence between globally optimal solutions of the primal MINLP
and the reformulated MI-SOCP (up to per-user phase alignment). -/
theorem lemma1_feasibility {L K : ℕ} (sys : CRANSystem L K) (hvalid : sys.ValidParams)
    {phiPri phiRef : NetworkConfig sys}
    (hpri : IsOptimalPri sys phiPri) (href : IsOptimalRef sys phiRef) :
    phiRef ∈ FeasiblePri sys ∧
      ∃ phiPri' ∈ FeasibleRef sys,
        networkPowerObjective sys phiPri' = networkPowerObjective sys phiPri ∧
          refObjective sys phiPri' = refObjective sys phiPri :=
  ⟨lemma1_optimalRef_mem_feasiblePri sys hvalid href,
    exists_feasibleRef_of_mem_feasiblePri sys hvalid ((isOptimalPri_def sys phiPri).mp hpri).1⟩

/-- Network power consumption gap bound `0 ≤ F(Φ^{(ref)}) - F(Φ^{(pri)}) ≤ ζ` between globally
optimal solutions of the reformulated MI-SOCP and primal MINLP. -/
theorem theorem1_approximation_gap {L K : ℕ} (sys : CRANSystem L K) (hvalid : sys.ValidParams)
    {phiPri phiRef : NetworkConfig sys}
    (hpri : IsOptimalPri sys phiPri) (href : IsOptimalRef sys phiRef) :
    0 ≤ networkPowerObjective sys phiRef - networkPowerObjective sys phiPri ∧
      networkPowerObjective sys phiRef - networkPowerObjective sys phiPri ≤ sys.zeta := by
  rcases (isOptimalPri_def sys phiPri).mp hpri with ⟨hpri_mem, hpri_min⟩
  rcases (isOptimalRef_def sys phiRef).mp href with ⟨href_mem, href_min⟩
  have href_in_pri : phiRef ∈ FeasiblePri sys :=
    lemma1_optimalRef_mem_feasiblePri sys hvalid href
  have hleft : 0 ≤ networkPowerObjective sys phiRef - networkPowerObjective sys phiPri := by
    have hle : networkPowerObjective sys phiPri ≤ networkPowerObjective sys phiRef :=
      hpri_min href_in_pri
    linarith
  obtain ⟨phiPri', hpri'_in_ref, _, hrefObj_eq⟩ :=
    exists_feasibleRef_of_mem_feasiblePri sys hvalid hpri_mem
  have href_opt_le : refObjective sys phiRef ≤ refObjective sys phiPri := by
    rw [← hrefObj_eq]
    exact href_min hpri'_in_ref
  rw [refObjective_def, refObjective_def] at href_opt_le
  have hc_nonneg : 0 ≤ sys.zeta / ((L : ℝ) * (K : ℝ)) := by
    refine div_nonneg hvalid.hzeta.le (mul_nonneg ?_ ?_)
    · exact Nat.cast_nonneg L
    · exact Nat.cast_nonneg K
  have hpri_bin : IsBinaryState phiPri := ((mem_feasiblePri_iff sys phiPri).mp hpri_mem).2.2.2.2
  have href_bin : IsBinaryState phiRef := ((mem_feasibleRef_iff sys phiRef).mp href_mem).2.2.2.2
  rw [isBinaryState_def] at hpri_bin href_bin
  have hsum_pri_le : ∑ l : Fin L, ∑ k : Fin K, phiPri.b l k ≤ (L : ℝ) * (K : ℝ) := by
    calc
      ∑ l : Fin L, ∑ k : Fin K, phiPri.b l k ≤ ∑ _l : Fin L, ∑ _k : Fin K, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rcases hpri_bin.2 l k with hb0 | hb1
        · linarith
        · linarith
      _ = (L : ℝ) * (K : ℝ) := by simp
  have hsum_ref_nonneg : 0 ≤ ∑ l : Fin L, ∑ k : Fin K, phiRef.b l k := by
    refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    rcases href_bin.2 l k with hb0 | hb1
    · linarith
    · linarith
  have hdiff_sum :
      (∑ l : Fin L, ∑ k : Fin K, phiPri.b l k) - (∑ l : Fin L, ∑ k : Fin K, phiRef.b l k) ≤
        (L : ℝ) * (K : ℝ) := by
    linarith
  have hLK_ne : ((L : ℝ) * (K : ℝ)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr hvalid.hL.ne'
    · exact Nat.cast_ne_zero.mpr hvalid.hK.ne'
  have hright : networkPowerObjective sys phiRef - networkPowerObjective sys phiPri ≤ sys.zeta := by
    calc
      networkPowerObjective sys phiRef - networkPowerObjective sys phiPri ≤
          (sys.zeta / ((L : ℝ) * (K : ℝ))) *
            ((∑ l : Fin L, ∑ k : Fin K, phiPri.b l k) -
              (∑ l : Fin L, ∑ k : Fin K, phiRef.b l k)) := by linarith
      _ ≤ (sys.zeta / ((L : ℝ) * (K : ℝ))) * ((L : ℝ) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_sum hc_nonneg
      _ = sys.zeta := div_mul_cancel₀ sys.zeta hLK_ne
  exact ⟨hleft, hright⟩

private def witnessSystem : CRANSystem 2 2 where
  N := fun _ ↦ 2
  h := fun l k ↦
    if l = 0 ∧ k = 0 then EuclideanSpace.single 0 (1 : ℂ)
    else if l = 1 ∧ k = 1 then EuclideanSpace.single 1 (1 : ℂ)
    else 0
  PMax := fun _ ↦ 10
  PCir := fun _ ↦ 6.8
  PSlp := fun _ ↦ 4.3
  eta := fun _ ↦ 0.25
  C := fun _ ↦ 1
  sigmaSq := fun _ ↦ 1
  gamma := fun _ ↦ 1
  zeta := 1 / 1000

private def witnessConfig : NetworkConfig witnessSystem where
  a := ![1, 1]
  b := ![![1, 0], ![0, 1]]
  w := fun l k ↦
    if l = 0 ∧ k = 0 then EuclideanSpace.single (0 : Fin 2) (2 : ℂ)
    else if l = 1 ∧ k = 1 then EuclideanSpace.single (1 : Fin 2) (2 : ℂ)
    else 0

private lemma witness_forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma witness_desiredSignal_0 : desiredSignal witnessSystem witnessConfig.w 0 = 2 := by
  rw [desiredSignal_def, Fin.sum_univ_two]
  have h10 : witnessSystem.h 1 0 = 0 := rfl
  have hw10 : witnessConfig.w 1 0 = 0 := rfl
  rw [h10, hw10, inner_zero_left, add_zero]
  change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (2 : ℂ)) = 2
  simp [EuclideanSpace.inner_single_left]

private lemma witness_desiredSignal_1 : desiredSignal witnessSystem witnessConfig.w 1 = 2 := by
  rw [desiredSignal_def, Fin.sum_univ_two]
  have h01 : witnessSystem.h 0 1 = 0 := rfl
  have hw01 : witnessConfig.w 0 1 = 0 := rfl
  rw [h01, hw01, inner_zero_left, zero_add]
  change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (2 : ℂ)) = 2
  simp [EuclideanSpace.inner_single_left]

private lemma witness_interference_0 : interferencePower witnessSystem witnessConfig.w 0 = 0 := by
  rw [interferencePower_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
  have hw01 : witnessConfig.w 0 1 = 0 := rfl
  have h10 : witnessSystem.h 1 0 = 0 := rfl
  rw [hw01, h10, inner_zero_right, inner_zero_left, add_zero, norm_zero, sq, mul_zero]

private lemma witness_interference_1 : interferencePower witnessSystem witnessConfig.w 1 = 0 := by
  rw [interferencePower_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
  have h01 : witnessSystem.h 0 1 = 0 := rfl
  have hw10 : witnessConfig.w 1 0 = 0 := rfl
  rw [h01, hw10, inner_zero_left, inner_zero_right, add_zero, norm_zero, sq, mul_zero]

private lemma witness_validParams : witnessSystem.ValidParams := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness_forall_fin2 _ (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
  · exact witness_forall_fin2 _
      (by norm_num [witnessSystem, CRANSystem.pCMS_def])
      (by norm_num [witnessSystem, CRANSystem.pCMS_def])
  · exact witness_forall_fin2 _ (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
  · exact witness_forall_fin2 _ (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
  · exact witness_forall_fin2 _ (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
  · norm_num [witnessSystem]

/-- Non-vacuity witness: there exists a 2-RRH, 2-MU C-RAN system satisfying all physical
positivity assumptions together with a configuration jointly feasible for both the primal MINLP
and the reformulated MI-SOCP. -/
theorem nonvacuous_cran_instance :
    ∃ (sys : CRANSystem 2 2) (phi : NetworkConfig sys),
      sys.ValidParams ∧ phi ∈ FeasiblePri sys ∧ phi ∈ FeasibleRef sys := by
  have hsingle0_ne : (EuclideanSpace.single (0 : Fin 2) (2 : ℂ) :
      EuclideanSpace ℂ (Fin (witnessSystem.N 0))) ≠ 0 := by
    intro h0
    have hnorm : ‖(EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (2 : ℂ))‖ =
        2 := by
      rw [PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (2 : ℂ)]
      norm_num
    have h0' : (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (2 : ℂ)) = 0 :=
      h0
    rw [h0', norm_zero] at hnorm
    norm_num at hnorm
  have hsingle1_ne : (EuclideanSpace.single (1 : Fin 2) (2 : ℂ) :
      EuclideanSpace ℂ (Fin (witnessSystem.N 1))) ≠ 0 := by
    intro h0
    have hnorm : ‖(EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (2 : ℂ))‖ =
        2 := by
      rw [PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (2 : ℂ)]
      norm_num
    have h0' : (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (2 : ℂ)) = 0 :=
      h0
    rw [h0', norm_zero] at hnorm
    norm_num at hnorm
  have hpri : witnessConfig ∈ FeasiblePri witnessSystem := by
    have hsinr : SatisfiesSINR witnessSystem witnessConfig.w := by
      rw [satisfiesSINR_def]
      refine witness_forall_fin2 _ ?_ ?_
      · rw [sinr_def, witness_desiredSignal_0, witness_interference_0]
        norm_num [witnessSystem]
      · rw [sinr_def, witness_desiredSignal_1, witness_interference_1]
        norm_num [witnessSystem]
    have hmaxp : SatisfiesMaxPower witnessSystem witnessConfig.w := by
      rw [satisfiesMaxPower_def]
      refine witness_forall_fin2 _ ?_ ?_
      · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
        have h00 : witnessConfig.w 0 0 =
            (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (2 : ℂ)) := rfl
        have h01 : witnessConfig.w 0 1 = 0 := rfl
        rw [h00, h01, norm_zero, zero_pow two_ne_zero, add_zero,
          PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
            (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (2 : ℂ)]
        norm_num [witnessSystem]
      · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
        have h10 : witnessConfig.w 1 0 = 0 := rfl
        have h11 : witnessConfig.w 1 1 =
            (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (2 : ℂ)) := rfl
        rw [h10, h11, norm_zero, zero_pow two_ne_zero, zero_add,
          PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
            (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (2 : ℂ)]
        norm_num [witnessSystem]
    have hfront : SatisfiesFronthaulPri witnessSystem witnessConfig := by
      rw [satisfiesFronthaulPri_def]
      refine witness_forall_fin2 _ ?_ ?_ <;>
        · rw [Fin.sum_univ_two]; simp [witnessSystem, witnessConfig]
    have hlog : UserAssocLogical1 witnessConfig := by
      rw [userAssocLogical1_def]
      refine ⟨witness_forall_fin2 _ ?_ ?_,
        witness_forall_fin2 _ (witness_forall_fin2 _ ?_ ?_) (witness_forall_fin2 _ ?_ ?_)⟩
      · constructor <;> intro h
        · have h0 := h 0; simp [witnessConfig] at h0
        · simp [witnessConfig] at h
      · constructor <;> intro h
        · have h1 := h 1; simp [witnessConfig] at h1
        · simp [witnessConfig] at h
      · simp [witnessConfig, hsingle0_ne]
      · simp [witnessConfig]
      · simp [witnessConfig]
      · simp [witnessConfig, hsingle1_ne]
    have hbin : IsBinaryState witnessConfig := by
      rw [isBinaryState_def]
      refine ⟨witness_forall_fin2 _ (by simp [witnessConfig]) (by simp [witnessConfig]),
        witness_forall_fin2 _
          (witness_forall_fin2 _ (by simp [witnessConfig]) (by simp [witnessConfig]))
          (witness_forall_fin2 _ (by simp [witnessConfig]) (by simp [witnessConfig]))⟩
    exact (mem_feasiblePri_iff witnessSystem witnessConfig).mpr
      ⟨hsinr, hmaxp, hfront, hlog, hbin⟩
  have hsoc : SatisfiesSOC witnessSystem witnessConfig.w := by
    rw [satisfiesSOC_def]
    refine ⟨witness_forall_fin2 _ ?_ ?_, witness_forall_fin2 _ ?_ ?_⟩
    · rw [witness_desiredSignal_0, witness_interference_0]; norm_num [witnessSystem]
    · rw [witness_desiredSignal_1, witness_interference_1]; norm_num [witnessSystem]
    · simp [witness_desiredSignal_0]
    · simp [witness_desiredSignal_1]
  exact ⟨witnessSystem, witnessConfig, witness_validParams, hpri,
    feasiblePri_sub_feasibleRef_of_satisfiesSOC witnessSystem hpri hsoc⟩

private def witnessOptConfig : NetworkConfig witnessSystem where
  a := ![1, 1]
  b := ![![1, 0], ![0, 1]]
  w := fun l k ↦
    if l = 0 ∧ k = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    else if l = 1 ∧ k = 1 then EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    else 0

private def witnessConConfig : NetworkConfig witnessSystem where
  a := fun _ ↦ 1 / Real.sqrt 10
  b := fun l k ↦ if l = k then 1 / Real.sqrt 10 else 0
  w := witnessOptConfig.w

private lemma witness_lower_bounds (psi : NetworkConfig witnessSystem)
    (hsoc_or_sinr : SatisfiesSINR witnessSystem psi.w) :
    1 ≤ ‖psi.w 0 0‖ ∧ 1 ≤ ‖psi.w 1 1‖ := by
  have hsinr0 := (satisfiesSINR_def witnessSystem psi.w).mp hsoc_or_sinr 0
  have hsinr1 := (satisfiesSINR_def witnessSystem psi.w).mp hsoc_or_sinr 1
  have h0 : 1 ≤ ‖psi.w 0 0‖ := by
    have hinterf_nn : 0 ≤ interferencePower witnessSystem psi.w 0 := by
      rw [interferencePower_def]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs : witnessSystem.sigmaSq 0 = 1 := rfl
    have hg : witnessSystem.gamma 0 = 1 := rfl
    rw [sinr_def, hg] at hsinr0
    have hsq : 1 ≤ ‖desiredSignal witnessSystem psi.w 0‖ ^ 2 := by
      have hpos : 0 < interferencePower witnessSystem psi.w 0 + witnessSystem.sigmaSq 0 := by
        linarith
      have hm := (le_div_iff₀ hpos).mp hsinr0
      linarith
    have hdes_ge : 1 ≤ ‖desiredSignal witnessSystem psi.w 0‖ := by
      nlinarith [norm_nonneg (desiredSignal witnessSystem psi.w 0)]
    have hdes_eq : desiredSignal witnessSystem psi.w 0 =
        inner ℂ (witnessSystem.h 0 0) (psi.w 0 0) := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have h10 : witnessSystem.h 1 0 = 0 := rfl
      rw [h10, inner_zero_left, add_zero]
    have hcs : ‖desiredSignal witnessSystem psi.w 0‖ ≤ ‖psi.w 0 0‖ := by
      rw [hdes_eq]
      have hle := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (witnessSystem.N 0))) _ _ _
        (witnessSystem.h 0 0) (psi.w 0 0)
      have hh0 : witnessSystem.h 0 0 =
          (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) := rfl
      have hh : ‖witnessSystem.h 0 0‖ = 1 := by
        rw [hh0, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
          (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
        simp
      simpa [hh] using hle
    exact le_trans hdes_ge hcs
  have h1 : 1 ≤ ‖psi.w 1 1‖ := by
    have hinterf_nn : 0 ≤ interferencePower witnessSystem psi.w 1 := by
      rw [interferencePower_def]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs : witnessSystem.sigmaSq 1 = 1 := rfl
    have hg : witnessSystem.gamma 1 = 1 := rfl
    rw [sinr_def, hg] at hsinr1
    have hsq : 1 ≤ ‖desiredSignal witnessSystem psi.w 1‖ ^ 2 := by
      have hpos : 0 < interferencePower witnessSystem psi.w 1 + witnessSystem.sigmaSq 1 := by
        linarith
      have hm := (le_div_iff₀ hpos).mp hsinr1
      linarith
    have hdes_ge : 1 ≤ ‖desiredSignal witnessSystem psi.w 1‖ := by
      nlinarith [norm_nonneg (desiredSignal witnessSystem psi.w 1)]
    have hdes_eq : desiredSignal witnessSystem psi.w 1 =
        inner ℂ (witnessSystem.h 1 1) (psi.w 1 1) := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have h01 : witnessSystem.h 0 1 = 0 := rfl
      rw [h01, inner_zero_left, zero_add]
    have hcs : ‖desiredSignal witnessSystem psi.w 1‖ ≤ ‖psi.w 1 1‖ := by
      rw [hdes_eq]
      have hle := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin (witnessSystem.N 1))) _ _ _
        (witnessSystem.h 1 1) (psi.w 1 1)
      have hh1 : witnessSystem.h 1 1 =
          (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) := rfl
      have hh : ‖witnessSystem.h 1 1‖ = 1 := by
        rw [hh1, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
          (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
        simp
      simpa [hh] using hle
    exact le_trans hdes_ge hcs
  exact ⟨h0, h1⟩

private lemma witnessOptConfig_soc : SatisfiesSOC witnessSystem witnessOptConfig.w := by
  have hd0 : desiredSignal witnessSystem witnessOptConfig.w 0 = 1 := by
    rw [desiredSignal_def, Fin.sum_univ_two]
    have h10 : witnessSystem.h 1 0 = 0 := rfl
    rw [h10, inner_zero_left, add_zero]
    change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
  have hd1 : desiredSignal witnessSystem witnessOptConfig.w 1 = 1 := by
    rw [desiredSignal_def, Fin.sum_univ_two]
    have h01 : witnessSystem.h 0 1 = 0 := rfl
    rw [h01, inner_zero_left, zero_add]
    change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 1
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
  have hi0 : interferencePower witnessSystem witnessOptConfig.w 0 = 0 := by
    rw [interferencePower_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
    have hw01 : witnessOptConfig.w 0 1 = 0 := rfl
    have h10 : witnessSystem.h 1 0 = 0 := rfl
    rw [hw01, h10, inner_zero_right, inner_zero_left, add_zero, norm_zero, sq, mul_zero]
  have hi1 : interferencePower witnessSystem witnessOptConfig.w 1 = 0 := by
    rw [interferencePower_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton, crossResponse_def, Fin.sum_univ_two]
    have h01 : witnessSystem.h 0 1 = 0 := rfl
    have hw10 : witnessOptConfig.w 1 0 = 0 := rfl
    rw [h01, hw10, inner_zero_left, inner_zero_right, add_zero, norm_zero, sq, mul_zero]
  rw [satisfiesSOC_def]
  refine ⟨witness_forall_fin2 _ ?_ ?_, witness_forall_fin2 _ ?_ ?_⟩
  · rw [hd0, hi0]; norm_num [witnessSystem]
  · rw [hd1, hi1]; norm_num [witnessSystem]
  · simp [hd0]
  · simp [hd1]

private lemma witnessOptConfig_maxPower : SatisfiesMaxPower witnessSystem witnessOptConfig.w := by
  rw [satisfiesMaxPower_def]
  refine witness_forall_fin2 _ ?_ ?_
  · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    have h00 : witnessOptConfig.w 0 0 =
        (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) := rfl
    have h01 : witnessOptConfig.w 0 1 = 0 := rfl
    rw [h00, h01, norm_zero, zero_pow two_ne_zero, add_zero,
      PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
    norm_num [witnessSystem]
  · rw [rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    have h10 : witnessOptConfig.w 1 0 = 0 := rfl
    have h11 : witnessOptConfig.w 1 1 =
        (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) := rfl
    rw [h10, h11, norm_zero, zero_pow two_ne_zero, zero_add,
      PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
    norm_num [witnessSystem]

private lemma witnessOptConfig_obj :
    networkPowerObjective witnessSystem witnessOptConfig = 13 := by
  rw [networkPowerObjective_def, Fin.sum_univ_two, rrhTransmitPowerNormSq_def,
    rrhTransmitPowerNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have ha0 : witnessOptConfig.a 0 = 1 := rfl
  have ha1 : witnessOptConfig.a 1 = 1 := rfl
  have hw00 : witnessOptConfig.w 0 0 =
      (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) := rfl
  have hnorm00 : ‖witnessOptConfig.w 0 0‖ = 1 := by
    rw [hw00, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
      (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
    simp
  have hw01 : witnessOptConfig.w 0 1 = 0 := rfl
  have hw10 : witnessOptConfig.w 1 0 = 0 := rfl
  have hw11 : witnessOptConfig.w 1 1 =
      (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) := rfl
  have hnorm11 : ‖witnessOptConfig.w 1 1‖ = 1 := by
    rw [hw11, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
      (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
    simp
  rw [ha0, ha1, hnorm00, hw01, hw10, hnorm11]
  norm_num [witnessSystem, CRANSystem.pCMS_def]

private lemma witnessOptConfig_mem_feasiblePri :
    witnessOptConfig ∈ FeasiblePri witnessSystem := by
  have hsingle0_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) :
      EuclideanSpace ℂ (Fin (witnessSystem.N 0))) ≠ 0 := by
    intro h0
    have hnorm : ‖(EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ))‖ =
        1 := by
      rw [PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
      simp
    have h0' : (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) =
        0 := h0
    rw [h0', norm_zero] at hnorm
    norm_num at hnorm
  have hsingle1_ne : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) :
      EuclideanSpace ℂ (Fin (witnessSystem.N 1))) ≠ 0 := by
    intro h0
    have hnorm : ‖(EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ))‖ =
        1 := by
      rw [PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
      simp
    have h0' : (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) =
        0 := h0
    rw [h0', norm_zero] at hnorm
    norm_num at hnorm
  have hsinr := satisfiesSINR_of_satisfiesSOC witnessSystem
    witness_validParams.hgamma witness_validParams.hsigma witnessOptConfig_soc
  have hfront : SatisfiesFronthaulPri witnessSystem witnessOptConfig := by
    rw [satisfiesFronthaulPri_def]
    refine witness_forall_fin2 _ ?_ ?_ <;>
      · rw [Fin.sum_univ_two]; simp [witnessSystem, witnessOptConfig]
  have hlog : UserAssocLogical1 witnessOptConfig := by
    rw [userAssocLogical1_def]
    refine ⟨witness_forall_fin2 _ ?_ ?_,
      witness_forall_fin2 _ (witness_forall_fin2 _ ?_ ?_) (witness_forall_fin2 _ ?_ ?_)⟩
    · constructor <;> intro h
      · have h0 := h 0; simp [witnessOptConfig] at h0
      · simp [witnessOptConfig] at h
    · constructor <;> intro h
      · have h1 := h 1; simp [witnessOptConfig] at h1
      · simp [witnessOptConfig] at h
    · simp [witnessOptConfig, hsingle0_ne]
    · simp [witnessOptConfig]
    · simp [witnessOptConfig]
    · simp [witnessOptConfig, hsingle1_ne]
  have hbin : IsBinaryState witnessOptConfig := by
    rw [isBinaryState_def]
    refine ⟨witness_forall_fin2 _ (by simp [witnessOptConfig]) (by simp [witnessOptConfig]),
      witness_forall_fin2 _
        (witness_forall_fin2 _ (by simp [witnessOptConfig]) (by simp [witnessOptConfig]))
        (witness_forall_fin2 _ (by simp [witnessOptConfig]) (by simp [witnessOptConfig]))⟩
  exact (mem_feasiblePri_iff witnessSystem witnessOptConfig).mpr
    ⟨hsinr, witnessOptConfig_maxPower, hfront, hlog, hbin⟩

private lemma witnessOptConfig_isOptimalPri :
    IsOptimalPri witnessSystem witnessOptConfig := by
  refine (isOptimalPri_def witnessSystem witnessOptConfig).mpr
    ⟨witnessOptConfig_mem_feasiblePri, fun psi hpsi ↦ ?_⟩
  have hpsi_pri := (mem_feasiblePri_iff witnessSystem psi).mp hpsi
  obtain ⟨hw00, hw11⟩ := witness_lower_bounds psi hpsi_pri.1
  have hlog := (userAssocLogical1_def psi).mp hpsi_pri.2.2.2.1
  have hbin := (isBinaryState_def psi).mp hpsi_pri.2.2.2.2
  have ha0 : psi.a 0 = 1 := by
    rcases hbin.1 0 with h | h
    · have hw0 : psi.w 0 0 = 0 := (hlog.2 0 0).mp ((hlog.1 0).mpr h 0)
      rw [hw0, norm_zero] at hw00; norm_num at hw00
    · exact h
  have ha1 : psi.a 1 = 1 := by
    rcases hbin.1 1 with h | h
    · have hw1 : psi.w 1 1 = 0 := (hlog.2 1 1).mp ((hlog.1 1).mpr h 1)
      rw [hw1, norm_zero] at hw11; norm_num at hw11
    · exact h
  change networkPowerObjective witnessSystem witnessOptConfig ≤
    networkPowerObjective witnessSystem psi
  rw [witnessOptConfig_obj, networkPowerObjective_def, Fin.sum_univ_two,
    rrhTransmitPowerNormSq_def, rrhTransmitPowerNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two,
    ha0, ha1]
  have hsq0 : 1 ≤ ‖psi.w 0 0‖ ^ 2 := by nlinarith
  have hsq1 : 1 ≤ ‖psi.w 1 1‖ ^ 2 := by nlinarith
  have hsq01 : 0 ≤ ‖psi.w 0 1‖ ^ 2 := sq_nonneg _
  have hsq10 : 0 ≤ ‖psi.w 1 0‖ ^ 2 := sq_nonneg _
  have hp0 : witnessSystem.pCMS 0 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
  have hp1 : witnessSystem.pCMS 1 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
  have he0 : 1 / witnessSystem.eta 0 = 4 := by norm_num [witnessSystem]
  have he1 : 1 / witnessSystem.eta 1 = 4 := by norm_num [witnessSystem]
  rw [hp0, hp1, he0, he1]
  linarith

/-- Joint non-vacuity optimality witness on a non-degenerate 2-RRH, 2-MU C-RAN system: the
system parameters satisfy `ValidParams` and `0 < C_l`, while explicit configurations jointly
attain global optimality in the primal MINLP (`IsOptimalPri`), the reformulated MI-SOCP
(`IsOptimalRef`), and the continuous relaxation (`IsOptimalCon`). -/
theorem nonvacuous_cran_optimality_instance :
    ∃ (sys : CRANSystem 2 2) (phiPriRef phiCon : NetworkConfig sys),
      sys.ValidParams ∧ (∀ l, 0 < sys.C l) ∧
        IsOptimalPri sys phiPriRef ∧ IsOptimalRef sys phiPriRef ∧ IsOptimalCon sys phiCon := by
  have hC : ∀ l : Fin 2, 0 < witnessSystem.C l := fun l ↦ by fin_cases l <;> decide
  have href_mem : witnessOptConfig ∈ FeasibleRef witnessSystem :=
    feasiblePri_sub_feasibleRef_of_satisfiesSOC witnessSystem
      witnessOptConfig_mem_feasiblePri witnessOptConfig_soc
  have hc_pos : 0 < (1 : ℝ) / Real.sqrt 10 :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc_le1 : (1 : ℝ) / Real.sqrt 10 ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 10 := Real.sqrt_le_sqrt (by norm_num)
  have hcon_mem : witnessConConfig ∈ FeasibleCon witnessSystem := by
    rw [mem_feasibleCon_iff]
    refine ⟨witnessOptConfig_soc, witnessOptConfig_maxPower, ?_, ?_, ?_⟩
    · rw [satisfiesFronthaulRef_def]
      refine witness_forall_fin2 _ ?_ ?_ <;>
        · rw [Fin.sum_univ_two]; simp [witnessSystem, witnessConConfig]
    · rw [satisfiesBigMPower_def]
      refine witness_forall_fin2 _ (witness_forall_fin2 _ ?_ ?_) (witness_forall_fin2 _ ?_ ?_)
      · have hne : Real.sqrt (10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hw00 : witnessConConfig.w 0 0 =
            (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) := rfl
        have hb00 : witnessConConfig.b 0 0 = 1 / Real.sqrt 10 := by simp [witnessConConfig]
        have hp0 : witnessSystem.PMax 0 = 10 := rfl
        rw [hw00, hb00, hp0, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
          (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
        simp [hne]
      · have hw01 : witnessConConfig.w 0 1 = 0 := rfl
        have hb01 : witnessConConfig.b 0 1 = 0 := by simp [witnessConConfig]
        rw [hw01, hb01, norm_zero, zero_mul]
      · have hw10 : witnessConConfig.w 1 0 = 0 := rfl
        have hb10 : witnessConConfig.b 1 0 = 0 := by simp [witnessConConfig]
        rw [hw10, hb10, norm_zero, zero_mul]
      · have hne : Real.sqrt (10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hw11 : witnessConConfig.w 1 1 =
            (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) := rfl
        have hb11 : witnessConConfig.b 1 1 = 1 / Real.sqrt 10 := by simp [witnessConConfig]
        have hp1 : witnessSystem.PMax 1 = 10 := rfl
        rw [hw11, hb11, hp1, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
          (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
        simp [hne]
    · rw [isRelaxedState_def]
      refine ⟨witness_forall_fin2 _ ⟨hc_pos.le, hc_le1⟩ ⟨hc_pos.le, hc_le1⟩,
        witness_forall_fin2 _
          (witness_forall_fin2 _
            (by simpa [witnessConConfig] using And.intro hc_pos.le hc_le1)
            (by simp [witnessConConfig]))
          (witness_forall_fin2 _
            (by simp [witnessConConfig])
            (by simpa [witnessConConfig] using And.intro hc_pos.le hc_le1))⟩
  have href_min : IsMinOn (refObjective witnessSystem) (FeasibleRef witnessSystem)
      witnessOptConfig := by
    intro psi hpsi
    have hpsi_ref := (mem_feasibleRef_iff witnessSystem psi).mp hpsi
    have hsinr := satisfiesSINR_of_satisfiesSOC witnessSystem
      witness_validParams.hgamma witness_validParams.hsigma hpsi_ref.1
    obtain ⟨hw00, hw11⟩ := witness_lower_bounds psi hsinr
    have hbigM := (satisfiesBigMPower_def witnessSystem psi).mp hpsi_ref.2.2.2.1
    have hfront := (satisfiesFronthaulRef_def witnessSystem psi).mp hpsi_ref.2.2.1
    have hbin := (isBinaryState_def psi).mp hpsi_ref.2.2.2.2
    have hsqrt10_pos : 0 < Real.sqrt (10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hb00 : psi.b 0 0 = 1 := by
      rcases hbin.2 0 0 with h | h
      · have hm := hbigM 0 0; rw [h, zero_mul] at hm; linarith
      · exact h
    have hb11 : psi.b 1 1 = 1 := by
      rcases hbin.2 1 1 with h | h
      · have hm := hbigM 1 1; rw [h, zero_mul] at hm; linarith
      · exact h
    have hb01_nn : 0 ≤ psi.b 0 1 := by rcases hbin.2 0 1 with h | h <;> linarith
    have hb10_nn : 0 ≤ psi.b 1 0 := by rcases hbin.2 1 0 with h | h <;> linarith
    have ha0 : psi.a 0 = 1 := by
      rcases hbin.1 0 with h | h
      · have hf := hfront 0; rw [Fin.sum_univ_two, h, zero_mul] at hf; linarith
      · exact h
    have ha1 : psi.a 1 = 1 := by
      rcases hbin.1 1 with h | h
      · have hf := hfront 1; rw [Fin.sum_univ_two, h, zero_mul] at hf; linarith
      · exact h
    change refObjective witnessSystem witnessOptConfig ≤ refObjective witnessSystem psi
    rw [refObjective_def, refObjective_def, witnessOptConfig_obj, networkPowerObjective_def]
    simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    rw [ha0, ha1, hb00, hb11]
    have hsq0 : 1 ≤ ‖psi.w 0 0‖ ^ 2 := by nlinarith
    have hsq1 : 1 ≤ ‖psi.w 1 1‖ ^ 2 := by nlinarith
    have hsq01 : 0 ≤ ‖psi.w 0 1‖ ^ 2 := sq_nonneg _
    have hsq10 : 0 ≤ ‖psi.w 1 0‖ ^ 2 := sq_nonneg _
    have hopt_b : witnessOptConfig.b 0 0 = 1 ∧ witnessOptConfig.b 0 1 = 0 ∧
        witnessOptConfig.b 1 0 = 0 ∧ witnessOptConfig.b 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    rw [hopt_b.1, hopt_b.2.1, hopt_b.2.2.1, hopt_b.2.2.2]
    have hp0 : witnessSystem.pCMS 0 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
    have hp1 : witnessSystem.pCMS 1 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
    have he0 : 1 / witnessSystem.eta 0 = 4 := by norm_num [witnessSystem]
    have he1 : 1 / witnessSystem.eta 1 = 4 := by norm_num [witnessSystem]
    have hz : witnessSystem.zeta / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 / 4000 := by
      norm_num [witnessSystem]
    rw [hp0, hp1, he0, he1, hz]
    linarith
  have hcon_min : IsMinOn (refObjective witnessSystem) (FeasibleCon witnessSystem)
      witnessConConfig := by
    intro psi hpsi
    have hpsi_con := (mem_feasibleCon_iff witnessSystem psi).mp hpsi
    have hsinr := satisfiesSINR_of_satisfiesSOC witnessSystem
      witness_validParams.hgamma witness_validParams.hsigma hpsi_con.1
    obtain ⟨hw00, hw11⟩ := witness_lower_bounds psi hsinr
    have hbigM := (satisfiesBigMPower_def witnessSystem psi).mp hpsi_con.2.2.2.1
    have hfront := (satisfiesFronthaulRef_def witnessSystem psi).mp hpsi_con.2.2.1
    have hrel := (isRelaxedState_def psi).mp hpsi_con.2.2.2.2
    have hsqrt10_pos : 0 < Real.sqrt (10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hb00 : 1 / Real.sqrt 10 ≤ psi.b 0 0 := by
      have hm := hbigM 0 0
      have hp : witnessSystem.PMax 0 = 10 := rfl
      rw [hp] at hm
      exact (div_le_iff₀ hsqrt10_pos).mpr (by linarith)
    have hb11 : 1 / Real.sqrt 10 ≤ psi.b 1 1 := by
      have hm := hbigM 1 1
      have hp : witnessSystem.PMax 1 = 10 := rfl
      rw [hp] at hm
      exact (div_le_iff₀ hsqrt10_pos).mpr (by linarith)
    have hb01_nn : 0 ≤ psi.b 0 1 := (hrel.2 0 1).1
    have hb10_nn : 0 ≤ psi.b 1 0 := (hrel.2 1 0).1
    have ha0 : 1 / Real.sqrt 10 ≤ psi.a 0 := by
      have hf := hfront 0
      rw [Fin.sum_univ_two] at hf
      have hc : (witnessSystem.C 0 : ℝ) = 1 := by simp [witnessSystem]
      rw [hc, mul_one] at hf
      linarith
    have ha1 : 1 / Real.sqrt 10 ≤ psi.a 1 := by
      have hf := hfront 1
      rw [Fin.sum_univ_two] at hf
      have hc : (witnessSystem.C 1 : ℝ) = 1 := by simp [witnessSystem]
      rw [hc, mul_one] at hf
      linarith
    change refObjective witnessSystem witnessConConfig ≤ refObjective witnessSystem psi
    rw [refObjective_def, refObjective_def, networkPowerObjective_def,
      networkPowerObjective_def]
    simp_rw [Fin.sum_univ_two, rrhTransmitPowerNormSq_def, Fin.sum_univ_two]
    have hc_vals :
        witnessConConfig.a 0 = 1 / Real.sqrt 10 ∧ witnessConConfig.a 1 = 1 / Real.sqrt 10 ∧
          witnessConConfig.b 0 0 = 1 / Real.sqrt 10 ∧ witnessConConfig.b 0 1 = 0 ∧
          witnessConConfig.b 1 0 = 0 ∧ witnessConConfig.b 1 1 = 1 / Real.sqrt 10 :=
      ⟨rfl, rfl, by simp [witnessConConfig], by simp [witnessConConfig],
        by simp [witnessConConfig], by simp [witnessConConfig]⟩
    have hw00 : witnessConConfig.w 0 0 =
        (EuclideanSpace.single (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)) := rfl
    have hw11 : witnessConConfig.w 1 1 =
        (EuclideanSpace.single (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)) := rfl
    have hnorm00 : ‖witnessConConfig.w 0 0‖ = 1 := by
      rw [hw00, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 0) ↦ ℂ)
        (⟨0, by decide⟩ : Fin (witnessSystem.N 0)) (1 : ℂ)]
      simp
    have hnorm11 : ‖witnessConConfig.w 1 1‖ = 1 := by
      rw [hw11, PiLp.norm_single 2 (fun _ : Fin (witnessSystem.N 1) ↦ ℂ)
        (⟨1, by decide⟩ : Fin (witnessSystem.N 1)) (1 : ℂ)]
      simp
    have hw01 : witnessConConfig.w 0 1 = 0 := rfl
    have hw10 : witnessConConfig.w 1 0 = 0 := rfl
    rw [hc_vals.1, hc_vals.2.1, hc_vals.2.2.1, hc_vals.2.2.2.1, hc_vals.2.2.2.2.1,
      hc_vals.2.2.2.2.2, hnorm00, hw01, hw10, hnorm11]
    have hsq0 : 1 ≤ ‖psi.w 0 0‖ ^ 2 := by nlinarith
    have hsq1 : 1 ≤ ‖psi.w 1 1‖ ^ 2 := by nlinarith
    have hsq01 : 0 ≤ ‖psi.w 0 1‖ ^ 2 := sq_nonneg _
    have hsq10 : 0 ≤ ‖psi.w 1 0‖ ^ 2 := sq_nonneg _
    have hp0 : witnessSystem.pCMS 0 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
    have hp1 : witnessSystem.pCMS 1 = 2.5 := by norm_num [witnessSystem, CRANSystem.pCMS_def]
    have he0 : 1 / witnessSystem.eta 0 = 4 := by norm_num [witnessSystem]
    have he1 : 1 / witnessSystem.eta 1 = 4 := by norm_num [witnessSystem]
    have hz : witnessSystem.zeta / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 / 4000 := by
      norm_num [witnessSystem]
    rw [hp0, hp1, he0, he1, hz]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add, one_pow]
    linarith
  exact ⟨witnessSystem, witnessOptConfig, witnessConConfig, witness_validParams, hC,
    witnessOptConfig_isOptimalPri,
    (isOptimalRef_def witnessSystem witnessOptConfig).mpr ⟨href_mem, href_min⟩,
    (isOptimalCon_def witnessSystem witnessConConfig).mpr ⟨hcon_mem, hcon_min⟩⟩

/-- Counterexample showing that a globally optimal primal solution `phiPri` need not belong
directly to `FeasibleRef sys` without per-user phase alignment under all standing assumptions
(including `0 < C_l` and all-active primal feasibility) on a non-degenerate `2`-RRH, `2`-MU
C-RAN system. -/
theorem lemma1_literal_inclusion_counterexample :
    ∃ (sys : CRANSystem 2 2) (phiPri : NetworkConfig sys),
      sys.ValidParams ∧ (∀ l, 0 < sys.C l) ∧ (∀ l, phiPri.a l = 1) ∧
        IsOptimalPri sys phiPri ∧ phiPri ∉ FeasibleRef sys := by
  let phiNeg : NetworkConfig witnessSystem :=
    phaseRotateConfig (fun _ ↦ (-1 : ℂ)) witnessOptConfig
  have hu : ∀ k : Fin 2, ‖(-1 : ℂ)‖ = 1 := fun _ ↦ by simp
  have hC : ∀ l : Fin 2, 0 < witnessSystem.C l := fun l ↦ by fin_cases l <;> decide
  have hopt0 := (isOptimalPri_def witnessSystem witnessOptConfig).mp
    witnessOptConfig_isOptimalPri
  have hpri0 := (mem_feasiblePri_iff witnessSystem witnessOptConfig).mp hopt0.1
  have hmem : phiNeg ∈ FeasiblePri witnessSystem := by
    rw [mem_feasiblePri_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [phaseRotateConfig_w]
      exact (satisfiesSINR_phaseRotate witnessSystem hu witnessOptConfig.w).mpr hpri0.1
    · rw [phaseRotateConfig_w]
      exact (satisfiesMaxPower_phaseRotate witnessSystem hu witnessOptConfig.w).mpr hpri0.2.1
    · have hf := hpri0.2.2.1
      rw [satisfiesFronthaulPri_def] at hf ⊢
      simpa [phiNeg] using hf
    · exact (userAssocLogical1_phaseRotate hu witnessOptConfig).mpr hpri0.2.2.2.1
    · have hb := hpri0.2.2.2.2
      rw [isBinaryState_def] at hb ⊢
      simpa [phiNeg] using hb
  have hmin : IsMinOn (networkPowerObjective witnessSystem) (FeasiblePri witnessSystem) phiNeg := by
    intro psi hpsi
    change networkPowerObjective witnessSystem phiNeg ≤ networkPowerObjective witnessSystem psi
    dsimp only [phiNeg]
    rw [networkPowerObjective_phaseRotate witnessSystem hu witnessOptConfig]
    exact hopt0.2 hpsi
  have hdes : desiredSignal witnessSystem phiNeg.w 0 = (-1 : ℂ) := by
    have hd0 : desiredSignal witnessSystem witnessOptConfig.w 0 = 1 := by
      rw [desiredSignal_def, Fin.sum_univ_two]
      have h10 : witnessSystem.h 1 0 = 0 := rfl
      rw [h10, inner_zero_left, add_zero]
      change inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    rw [desiredSignal_def, ← crossResponse_def, phaseRotateConfig_w,
      crossResponse_phaseRotate, crossResponse_def, ← desiredSignal_def, hd0]
    norm_num
  have hnot_ref : phiNeg ∉ FeasibleRef witnessSystem := by
    intro href
    have hsoc := ((mem_feasibleRef_iff witnessSystem phiNeg).mp href).1
    have h0 := ((satisfiesSOC_def witnessSystem phiNeg.w).mp hsoc).1 0
    have hre : (desiredSignal witnessSystem phiNeg.w 0).re = -1 := by
      rw [hdes]
      simp
    have hsqrt_nn : 0 ≤ Real.sqrt (interferencePower witnessSystem phiNeg.w 0 +
        witnessSystem.sigmaSq 0) := Real.sqrt_nonneg _
    have hg : witnessSystem.gamma 0 = 1 := rfl
    rw [hre, hg] at h0
    norm_num at h0
    linarith
  exact ⟨witnessSystem, phiNeg, witness_validParams, hC,
    fun l ↦ by dsimp [phiNeg]; rw [phaseRotateConfig_a]; fin_cases l <;> rfl,
    (isOptimalPri_def witnessSystem phiNeg).mpr ⟨hmem, hmin⟩, hnot_ref⟩

end Papers.arxiv_1606_07241
