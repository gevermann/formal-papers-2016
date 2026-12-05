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

public import Papers.arxiv_1606_07241.Defs

/-!
# Power Model Equivalences and Second-Order Cone QoS Reformulation

- **Source correspondence (`arXiv:1606.07241v1`, Sections II-B and III-B)**:
  - `userAssocLogical1_iff_userAssocLogical2`: Equivalence between the zero-indicator and
    active-indicator forms of the user association constraints (`CRAN.tex:159-172`, Eqs. (5)–(6)).
  - `rrhPowerTra_eq_simplified`, `rrhPower_eq_simplified`, `sum_rrhPower_eq_slp_add_objective`:
    Simplifications of transmitting power, total RRH power, and sum network power
    (`CRAN.tex:174-197`, Eqs. (7)–(9)).
  - `satisfiesSINR_of_satisfiesSOC`, `phaseRotateBeamformers`, `phaseRotateConfig`,
    `phaseAlignUnit`, `phaseAlignBeamformers`, `phaseAlignConfig`,
    `satisfiesSOC_phaseAlign_of_satisfiesSINR`: Forward SOC-to-SINR implication and converse
    SINR-to-SOC equivalence via unit-modulus per-user phase alignment (`CRAN.tex:237-244`,
    Eqs. (12b), (13a)–(13b)).
- **Formalization notes**: None in these algebraic and phase-rotation identities; see
  `Transformation.lean` and `Papers/arxiv_1606_07241/README.md` (`## Formalization Notes`) for
  the effect of phase invariance on Lemma 1.
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

/-- Equivalence between the zero-indicator form and the active-indicator form of the user
association logical constraints on binary indicator states. -/
theorem userAssocLogical1_iff_userAssocLogical2 {L K : ℕ} {sys : CRANSystem L K}
    {phi : NetworkConfig sys} (hbin : IsBinaryState phi) :
    UserAssocLogical1 phi ↔ UserAssocLogical2 phi := by
  rw [isBinaryState_def] at hbin
  rw [userAssocLogical1_def, userAssocLogical2_def]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
    · have ha01 := hbin.1 l
      have hiff := ha l
      constructor
      · rintro ⟨k, hbk⟩
        rcases ha01 with ha0 | ha1
        · exfalso
          exact hbk ((hiff.mpr ha0) k)
        · exact ha1
      · intro ha1
        by_contra hno
        push Not at hno
        have ha0 : phi.a l = 0 := hiff.mp hno
        linarith
    · have hb01 := hbin.2 l k
      have hiff := hb l k
      constructor
      · intro hb1 hw0
        have hb0 : phi.b l k = 0 := hiff.mpr hw0
        linarith
      · intro hwne
        rcases hb01 with hb0 | hb1
        · exact False.elim (hwne (hiff.mp hb0))
        · exact hb1
  · rintro ⟨ha, hb⟩
    refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
    · have ha01 := hbin.1 l
      have hiff := ha l
      constructor
      · intro hall
        rcases ha01 with ha0 | ha1
        · exact ha0
        · exfalso
          obtain ⟨k, hbk⟩ := hiff.mpr ha1
          exact hbk (hall k)
      · intro ha0 k
        by_contra hbk
        have ha1 : phi.a l = 1 := hiff.mp ⟨k, hbk⟩
        linarith
    · have hb01 := hbin.2 l k
      have hiff := hb l k
      constructor
      · intro hb0
        by_contra hwne
        have hb1 : phi.b l k = 1 := hiff.mpr hwne
        linarith
      · intro hw0
        rcases hb01 with hb0 | hb1
        · exact hb0
        · exact False.elim ((hiff.mp hb1) hw0)

/-- Under binary association indicators `b_{l,k} ∈ {0, 1}` and `b_{l,k} = 0 ↔ w_{l,k} = 0`,
`P_l^{CIR} + (1/η_l) ∑_k b_{l,k} ‖w_{l,k}‖^2 = P_l^{CIR} + (1/η_l) ∑_k ‖w_{l,k}‖^2`. -/
theorem rrhPowerTra_eq_simplified {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys)
    (hbin : IsBinaryState phi) (hlog : UserAssocLogical1 phi) (l : Fin L) :
    rrhPowerTra sys phi l = rrhPowerTraSimplified sys phi l := by
  rw [rrhPowerTra_def, rrhPowerTraSimplified_def, rrhTransmitPowerNormSq_def]
  rw [isBinaryState_def] at hbin
  rw [userAssocLogical1_def] at hlog
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hbin.2 l k with hb0 | hb1
  · have hw0 : phi.w l k = 0 := (hlog.2 l k).mp hb0
    simp [hb0, hw0]
  · simp [hb1]

/-- Under binary activity and association indicators satisfying the logical association
constraints, total RRH power consumption simplifies to
`P_l^{SLP} + a_l P_l^{CMS} + (1/η_l) ∑_k ‖w_{l,k}‖^2`. -/
theorem rrhPower_eq_simplified {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys)
    (hbin : IsBinaryState phi) (hlog : UserAssocLogical1 phi) (l : Fin L) :
    rrhPower sys phi l = rrhPowerSimplified sys phi l := by
  rw [rrhPower_def, rrhPowerTra_eq_simplified sys phi hbin hlog l,
    rrhPowerTraSimplified_def, rrhPowerSimplified_def, CRANSystem.pCMS_def]
  rw [isBinaryState_def] at hbin
  rw [userAssocLogical1_def] at hlog
  rcases hbin.1 l with ha0 | ha1
  · have hb0 : ∀ k : Fin K, phi.b l k = 0 := (hlog.1 l).mpr ha0
    have hw0 : ∀ k : Fin K, phi.w l k = 0 := fun k ↦ (hlog.2 l k).mp (hb0 k)
    have hsum0 : rrhTransmitPowerNormSq phi.w l = 0 := by
      rw [rrhTransmitPowerNormSq_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hw0 k]
    simp [ha0, hsum0]
  · simp only [ha1]
    ring

/-- Summing RRH power consumptions across all RRHs equals the constant sleep power baseline plus
the network power consumption objective. -/
theorem sum_rrhPower_eq_slp_add_objective {L K : ℕ} (sys : CRANSystem L K)
    (phi : NetworkConfig sys) (hbin : IsBinaryState phi) (hlog : UserAssocLogical1 phi) :
    ∑ l : Fin L, rrhPower sys phi l =
      (∑ l : Fin L, sys.PSlp l) + networkPowerObjective sys phi := by
  rw [networkPowerObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rrhPower_eq_simplified sys phi hbin hlog l, rrhPowerSimplified_def]
  ring

/-- Any beamformer satisfying the second-order cone constraints satisfies `SINR_k ≥ γ_k` for all
mobile users whenever `γ_k > 0` and `σ_k^2 > 0`. -/
theorem satisfiesSINR_of_satisfiesSOC {L K : ℕ} (sys : CRANSystem L K)
    (hgamma : ∀ k : Fin K, 0 < sys.gamma k) (hsigma : ∀ k : Fin K, 0 < sys.sigmaSq k)
    {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))}
    (hsoc : SatisfiesSOC sys w) :
    SatisfiesSINR sys w := by
  rw [satisfiesSOC_def] at hsoc
  rw [satisfiesSINR_def]
  intro k
  rw [sinr_def]
  set z : ℂ := desiredSignal sys w k
  set denom : ℝ := interferencePower sys w k + sys.sigmaSq k
  have hdenom_pos : 0 < denom := by
    have hnonneg : 0 ≤ interferencePower sys w k := by
      rw [interferencePower_def]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith [hsigma k]
  have hsqrt_gamma_pos : 0 < Real.sqrt (sys.gamma k) := Real.sqrt_pos.mpr (hgamma k)
  have h1 : Real.sqrt denom ≤ (1 / Real.sqrt (sys.gamma k)) * z.re := hsoc.1 k
  have h2 : z.im = 0 := hsoc.2 k
  have hre_nonneg : 0 ≤ z.re := by
    have hmul : 0 ≤ (1 / Real.sqrt (sys.gamma k)) * z.re :=
      le_trans (Real.sqrt_nonneg denom) h1
    exact nonneg_of_mul_nonneg_right hmul (one_div_pos.mpr hsqrt_gamma_pos)
  have hnorm_eq : ‖z‖ = z.re := by
    rw [Complex.norm_def, Complex.normSq_apply, h2]
    ring_nf
    exact Real.sqrt_sq hre_nonneg
  have hmul_le : Real.sqrt (sys.gamma k) * Real.sqrt denom ≤ z.re := by
    have h1' : Real.sqrt (sys.gamma k) * Real.sqrt denom ≤
        Real.sqrt (sys.gamma k) * ((1 / Real.sqrt (sys.gamma k)) * z.re) :=
      mul_le_mul_of_nonneg_left h1 hsqrt_gamma_pos.le
    have hcancel : Real.sqrt (sys.gamma k) * ((1 / Real.sqrt (sys.gamma k)) * z.re) = z.re := by
      field_simp [hsqrt_gamma_pos.ne']
    linarith
  have hsq : sys.gamma k * denom ≤ ‖z‖ ^ 2 := by
    have hsq0 : (Real.sqrt (sys.gamma k) * Real.sqrt denom) ^ 2 ≤ z.re ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hsqrt_gamma_pos.le (Real.sqrt_nonneg denom)) hmul_le 2
    rw [mul_pow, Real.sq_sqrt (hgamma k).le, Real.sq_sqrt hdenom_pos.le, ← hnorm_eq] at hsq0
    exact hsq0
  exact (le_div_iff₀ hdenom_pos).mpr hsq

/-- Per-user complex phase rotation `w_{l,k} ↦ u_k • w_{l,k}` of beamforming vectors. -/
def phaseRotateBeamformers {L K : ℕ} {N : Fin L → ℕ} (u : Fin K → ℂ)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)))
    (l : Fin L) (k : Fin K) : EuclideanSpace ℂ (Fin (N l)) :=
  u k • w l k

/-- Per-user complex phase rotation applied to a complete network configuration `Φ`. -/
def phaseRotateConfig {L K : ℕ} {sys : CRANSystem L K} (u : Fin K → ℂ)
    (phi : NetworkConfig sys) : NetworkConfig sys where
  a := phi.a
  b := phi.b
  w := phaseRotateBeamformers u phi.w

@[simp]
lemma phaseRotateConfig_a {L K : ℕ} {sys : CRANSystem L K} (u : Fin K → ℂ)
    (phi : NetworkConfig sys) :
    (phaseRotateConfig u phi).a = phi.a := by
  unfold phaseRotateConfig; rfl

@[simp]
lemma phaseRotateConfig_b {L K : ℕ} {sys : CRANSystem L K} (u : Fin K → ℂ)
    (phi : NetworkConfig sys) :
    (phaseRotateConfig u phi).b = phi.b := by
  unfold phaseRotateConfig; rfl

@[simp]
lemma phaseRotateConfig_w {L K : ℕ} {sys : CRANSystem L K} (u : Fin K → ℂ)
    (phi : NetworkConfig sys) :
    (phaseRotateConfig u phi).w = phaseRotateBeamformers u phi.w := by
  unfold phaseRotateConfig; rfl

lemma norm_phaseRotateBeamformers {L K : ℕ} {N : Fin L → ℕ} {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)))
    (l : Fin L) (k : Fin K) :
    ‖phaseRotateBeamformers u w l k‖ = ‖w l k‖ := by
  unfold phaseRotateBeamformers
  rw [norm_smul, hu k, one_mul]

lemma crossResponse_phaseRotate {L K : ℕ} (sys : CRANSystem L K) (u : Fin K → ℂ)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k i : Fin K) :
    crossResponse sys (phaseRotateBeamformers u w) k i = u i * crossResponse sys w k i := by
  rw [crossResponse_def, crossResponse_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold phaseRotateBeamformers
  rw [inner_smul_right]

lemma norm_crossResponse_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k i : Fin K) :
    ‖crossResponse sys (phaseRotateBeamformers u w) k i‖ = ‖crossResponse sys w k i‖ := by
  rw [crossResponse_phaseRotate, norm_mul, hu i, one_mul]

lemma sinr_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k : Fin K) :
    sinr sys (phaseRotateBeamformers u w) k = sinr sys w k := by
  rw [sinr_def, sinr_def, desiredSignal_def, ← crossResponse_def,
    desiredSignal_def, ← crossResponse_def, norm_crossResponse_phaseRotate sys hu w k k]
  congr 2
  rw [interferencePower_def, interferencePower_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_crossResponse_phaseRotate sys hu w k i]

lemma satisfiesSINR_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    SatisfiesSINR sys (phaseRotateBeamformers u w) ↔ SatisfiesSINR sys w := by
  simp only [satisfiesSINR_def, sinr_phaseRotate sys hu w]

lemma rrhTransmitPowerNormSq_phaseRotate {L K : ℕ} {N : Fin L → ℕ} {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l))) (l : Fin L) :
    rrhTransmitPowerNormSq (phaseRotateBeamformers u w) l = rrhTransmitPowerNormSq w l := by
  rw [rrhTransmitPowerNormSq_def, rrhTransmitPowerNormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_phaseRotateBeamformers hu w l k]

lemma satisfiesMaxPower_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    SatisfiesMaxPower sys (phaseRotateBeamformers u w) ↔ SatisfiesMaxPower sys w := by
  simp only [satisfiesMaxPower_def, rrhTransmitPowerNormSq_phaseRotate hu w]

lemma satisfiesBigMPower_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1) (phi : NetworkConfig sys) :
    SatisfiesBigMPower sys (phaseRotateConfig u phi) ↔ SatisfiesBigMPower sys phi := by
  simp only [satisfiesBigMPower_def, phaseRotateConfig_b, phaseRotateConfig_w,
    norm_phaseRotateBeamformers hu phi.w]

lemma userAssocLogical1_phaseRotate {L K : ℕ} {sys : CRANSystem L K} {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1) (phi : NetworkConfig sys) :
    UserAssocLogical1 (phaseRotateConfig u phi) ↔ UserAssocLogical1 phi := by
  rw [userAssocLogical1_def, userAssocLogical1_def]
  dsimp [phaseRotateConfig, phaseRotateBeamformers]
  refine and_congr Iff.rfl (forall₂_congr fun l k ↦ ?_)
  have huk : u k ≠ 0 := by
    intro h0
    have hnorm := hu k
    simp [h0] at hnorm
  simp [huk]

lemma networkPowerObjective_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1) (phi : NetworkConfig sys) :
    networkPowerObjective sys (phaseRotateConfig u phi) = networkPowerObjective sys phi := by
  rw [networkPowerObjective_def, networkPowerObjective_def]
  simp only [phaseRotateConfig_a, phaseRotateConfig_w, rrhTransmitPowerNormSq_phaseRotate hu phi.w]

lemma refObjective_phaseRotate {L K : ℕ} (sys : CRANSystem L K) {u : Fin K → ℂ}
    (hu : ∀ k : Fin K, ‖u k‖ = 1) (phi : NetworkConfig sys) :
    refObjective sys (phaseRotateConfig u phi) = refObjective sys phi := by
  rw [refObjective_def, refObjective_def, networkPowerObjective_phaseRotate sys hu phi,
    phaseRotateConfig_b]

/-- Unit-modulus phase-alignment multiplier rotating `desiredSignal sys w k` onto the
nonnegative real axis `[0, ∞)`. -/
def phaseAlignUnit {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k : Fin K) : ℂ :=
  if desiredSignal sys w k = 0 then 1
  else star (desiredSignal sys w k) / (‖desiredSignal sys w k‖ : ℂ)

lemma norm_phaseAlignUnit {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k : Fin K) :
    ‖phaseAlignUnit sys w k‖ = 1 := by
  unfold phaseAlignUnit
  split_ifs with h0
  · simp
  · have hnorm_ne : (‖desiredSignal sys w k‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_star,
      div_self hnorm_ne]

/-- Phase-aligned beamforming vectors making `∑_l ⟪h_{l,k}, w̃_{l,k}⟫ = ‖∑_l ⟪h_{l,k}, w_{l,k}⟫‖`
real and nonnegative for every user. -/
def phaseAlignBeamformers {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)) :=
  phaseRotateBeamformers (phaseAlignUnit sys w) w

lemma phaseAlignBeamformers_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    phaseAlignBeamformers sys w = phaseRotateBeamformers (phaseAlignUnit sys w) w := by
  unfold phaseAlignBeamformers; rfl

/-- Phase-aligned network configuration preserving `a` and `b` while rotating each user's
beamformers onto the nonnegative real desired-signal axis. -/
def phaseAlignConfig {L K : ℕ} {sys : CRANSystem L K}
    (phi : NetworkConfig sys) : NetworkConfig sys :=
  phaseRotateConfig (phaseAlignUnit sys phi.w) phi

lemma phaseAlignConfig_def {L K : ℕ} {sys : CRANSystem L K}
    (phi : NetworkConfig sys) :
    phaseAlignConfig phi = phaseRotateConfig (phaseAlignUnit sys phi.w) phi := by
  unfold phaseAlignConfig; rfl

lemma desiredSignal_phaseAlign {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) (k : Fin K) :
    desiredSignal sys (phaseAlignBeamformers sys w) k = (‖desiredSignal sys w k‖ : ℂ) := by
  unfold phaseAlignBeamformers
  rw [desiredSignal_def, ← crossResponse_def, crossResponse_phaseRotate,
    crossResponse_def, ← desiredSignal_def]
  unfold phaseAlignUnit
  set z : ℂ := desiredSignal sys w k
  split_ifs with h0
  · simp [h0]
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    have hmul : star z * z = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
      ring
    calc
      (star z / (‖z‖ : ℂ)) * z = (star z * z) / (‖z‖ : ℂ) := div_mul_eq_mul_div _ _ _
      _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by rw [hmul]
      _ = (‖z‖ : ℂ) := mul_div_cancel_right₀ _ hnorm_ne

/-- Any beamformer satisfying `SINR_k ≥ γ_k` for all users becomes feasible for the second-order
cone QoS constraints after unit-modulus per-user phase alignment. -/
theorem satisfiesSOC_phaseAlign_of_satisfiesSINR {L K : ℕ} (sys : CRANSystem L K)
    (hgamma : ∀ k : Fin K, 0 < sys.gamma k) (hsigma : ∀ k : Fin K, 0 < sys.sigmaSq k)
    {w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))}
    (hsinr : SatisfiesSINR sys w) :
    SatisfiesSOC sys (phaseAlignBeamformers sys w) := by
  rw [satisfiesSOC_def]
  rw [satisfiesSINR_def] at hsinr
  have hu : ∀ k : Fin K, ‖phaseAlignUnit sys w k‖ = 1 := norm_phaseAlignUnit sys w
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hdes : desiredSignal sys (phaseAlignBeamformers sys w) k =
        (‖desiredSignal sys w k‖ : ℂ) := desiredSignal_phaseAlign sys w k
    have hre : (desiredSignal sys (phaseAlignBeamformers sys w) k).re =
        ‖desiredSignal sys w k‖ := by
      rw [hdes, Complex.ofReal_re]
    have hinterf : interferencePower sys (phaseAlignBeamformers sys w) k =
        interferencePower sys w k := by
      rw [interferencePower_def, interferencePower_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold phaseAlignBeamformers
      rw [norm_crossResponse_phaseRotate sys hu w k i]
    rw [hre, hinterf]
    set denom : ℝ := interferencePower sys w k + sys.sigmaSq k
    have hdenom_pos : 0 < denom := by
      have hnonneg : 0 ≤ interferencePower sys w k := by
        rw [interferencePower_def]
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith [hsigma k]
    have hk_sinr : sys.gamma k ≤ ‖desiredSignal sys w k‖ ^ 2 / denom := by
      simpa [sinr_def, denom] using hsinr k
    have hmul : sys.gamma k * denom ≤ ‖desiredSignal sys w k‖ ^ 2 :=
      (le_div_iff₀ hdenom_pos).mp hk_sinr
    have hsqrt_le : Real.sqrt (sys.gamma k * denom) ≤ ‖desiredSignal sys w k‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_mul (hgamma k).le denom] at hsqrt_le
    have hsqrt_gamma_pos : 0 < Real.sqrt (sys.gamma k) := Real.sqrt_pos.mpr (hgamma k)
    calc
      Real.sqrt denom =
          (1 / Real.sqrt (sys.gamma k)) * (Real.sqrt (sys.gamma k) * Real.sqrt denom) := by
        field_simp [hsqrt_gamma_pos.ne']
      _ ≤ (1 / Real.sqrt (sys.gamma k)) * ‖desiredSignal sys w k‖ :=
        mul_le_mul_of_nonneg_left hsqrt_le (one_div_nonneg.mpr hsqrt_gamma_pos.le)
  · rw [desiredSignal_phaseAlign sys w k, Complex.ofReal_im]

end Papers.arxiv_1606_07241
