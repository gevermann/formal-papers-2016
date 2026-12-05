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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Downlink Cloud-RAN System Model, Power Model, and Optimization Formulations

- **Source correspondence (`arXiv:1606.07241v1`, Sections II–III)**:
  - `CRANSystem`, `CRANSystem.pCMS`, `CRANSystem.ValidParams`: System and power parameters in
    Section II (`CRAN.tex:115-197`, Eqs. (1)–(9)) together with standing positivity hypotheses
    (`γ_k > 0` at `CRAN.tex:207`, `ζ > 0` at `CRAN.tex:258`).
  - `NetworkConfig`, `crossResponse`, `desiredSignal`, `interferencePower`, `sinr`,
    `rrhTransmitPowerNormSq`, `rrhPowerTra`, `rrhPowerTraSimplified`, `rrhPower`,
    `rrhPowerSimplified`, `networkPowerObjective`: Baseband signals, SINR, RRH power model, and
    network power objective (`CRAN.tex:116-197`, Eqs. (1)–(9)).
  - `UserAssocLogical1`, `UserAssocLogical2`, `IsBinaryState`, `SatisfiesSINR`,
    `SatisfiesMaxPower`, `SatisfiesFronthaulPri`, `FeasiblePri`, `IsOptimalPri`: Primal MINLP
    `\mathscr{P}^{(pri)}` (`CRAN.tex:159-233`, Eqs. (5)–(6), (12a)–(12g)).
  - `SatisfiesSOC`: Second-order cone QoS constraints (`CRAN.tex:237-244`, Eqs. (13a)–(13b)).
  - `refObjective`, `SatisfiesFronthaulRef`, `SatisfiesBigMPower`, `FeasibleRef`,
    `IsOptimalRef`: Reformulated MI-SOCP `\mathscr{P}^{(ref)}` (`CRAN.tex:247-258`,
    Eqs. (14a)–(14f)).
  - `IsRelaxedState`, `FeasibleCon`, `IsOptimalCon`: Continuous relaxation
    `\mathscr{P}^{(con)}` (`CRAN.tex:325-333`, Eqs. (16a)–(16c)).
- **Formalization notes**: None in the definitions module itself; see downstream modules and
  `Papers/arxiv_1606_07241/README.md` (`## Formalization Notes`) for documented statement
  notes on `arXiv:1606.07241v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_1606_07241

/-- Parameters of a downlink Cloud-RAN with `L` multiple-antenna RRHs and `K` single-antenna
mobile users, specifying antenna counts `N`, complex channels `h`, power limits `PMax`, circuit
and sleep power consumptions `PCir` and `PSlp`, amplifier efficiencies `eta`, fronthaul capacities
`C`, noise powers `sigmaSq`, target SINRs `gamma`, and regularization weight `zeta`. -/
structure CRANSystem (L K : ℕ) where
  /-- Number of antennas at each RRH. -/
  N : Fin L → ℕ
  /-- Channel vector `h_{l,k} ∈ ℂ^{N_l}` from RRH `l` to mobile user `k`. -/
  h : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l))
  /-- Maximum transmit power of each RRH. -/
  PMax : Fin L → ℝ
  /-- Transmitting-state circuit power consumption of each RRH. -/
  PCir : Fin L → ℝ
  /-- Sleep-state power consumption of each RRH. -/
  PSlp : Fin L → ℝ
  /-- Radio frequency power amplifier efficiency of each RRH. -/
  eta : Fin L → ℝ
  /-- Fronthaul link capacity (maximum active user connections) of each RRH. -/
  C : Fin L → ℕ
  /-- Additive Gaussian noise variance at each mobile user. -/
  sigmaSq : Fin K → ℝ
  /-- Target SINR threshold of each mobile user. -/
  gamma : Fin K → ℝ
  /-- Positive regularization parameter weighting total active user-RRH associations. -/
  zeta : ℝ

/-- Difference `P_l^{CIR} - P_l^{SLP}` between active circuit power and sleep power at RRH `l`. -/
def CRANSystem.pCMS {L K : ℕ} (sys : CRANSystem L K) (l : Fin L) : ℝ :=
  sys.PCir l - sys.PSlp l

lemma CRANSystem.pCMS_def {L K : ℕ} (sys : CRANSystem L K) (l : Fin L) :
    sys.pCMS l = sys.PCir l - sys.PSlp l := by
  unfold CRANSystem.pCMS; rfl

/-- Standing physical positivity assumptions on the C-RAN system parameters: nonempty RRH and
user sets (`L, K > 0`), nonnegative maximum transmit powers (`P_l^{MAX} ≥ 0`), strictly higher
active circuit power than sleep power (`P_l^{CIR} > P_l^{SLP}`), positive amplifier efficiencies
(`η_l > 0`), positive noise variances (`σ_k^2 > 0`), positive target SINRs (`γ_k > 0`), and
positive regularization weight (`ζ > 0`). -/
structure CRANSystem.ValidParams {L K : ℕ} (sys : CRANSystem L K) : Prop where
  /-- At least one RRH is deployed (`L ≥ 1`). -/
  hL : 0 < L
  /-- At least one mobile user is served (`K ≥ 1`). -/
  hK : 0 < K
  /-- Maximum transmit power of each RRH is nonnegative. -/
  hPMax : ∀ l : Fin L, 0 ≤ sys.PMax l
  /-- Active circuit power strictly exceeds sleep power. -/
  hPCMS : ∀ l : Fin L, 0 < sys.pCMS l
  /-- Power amplifier efficiency is strictly positive. -/
  heta : ∀ l : Fin L, 0 < sys.eta l
  /-- Receiver noise power is strictly positive. -/
  hsigma : ∀ k : Fin K, 0 < sys.sigmaSq k
  /-- Target SINR threshold is strictly positive. -/
  hgamma : ∀ k : Fin K, 0 < sys.gamma k
  /-- Regularization constant is strictly positive. -/
  hzeta : 0 < sys.zeta

/-- Network decision state `Φ = {a_l, b_{l,k}, w_{l,k}}` consisting of RRH activity indicators
`a`, user association indicators `b`, and downlink beamforming vectors `w`. -/
@[ext]
structure NetworkConfig {L K : ℕ} (sys : CRANSystem L K) where
  /-- RRH power state indicator (`1` = transmitting, `0` = sleep). -/
  a : Fin L → ℝ
  /-- User association indicator (`1` = user `k` served by RRH `l`, `0` = otherwise). -/
  b : Fin L → Fin K → ℝ
  /-- Downlink beamforming vector `w_{l,k} ∈ ℂ^{N_l}` at RRH `l` for user `k`. -/
  w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))

/-- Combined channel-beamformer inner product `∑_{l=1}^L ⟪h_{l,k}, w_{l,i}⟫` at user `k` due to
the signal intended for user `i`. -/
def crossResponse {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k i : Fin K) : ℂ :=
  ∑ l : Fin L, inner ℂ (sys.h l k) (w l i)

lemma crossResponse_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k i : Fin K) :
    crossResponse sys w k i = ∑ l : Fin L, inner ℂ (sys.h l k) (w l i) := by
  unfold crossResponse; rfl

/-- Desired signal coefficient `∑_{l=1}^L ⟪h_{l,k}, w_{l,k}⟫` at user `k`. -/
def desiredSignal {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) : ℂ :=
  crossResponse sys w k k

lemma desiredSignal_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) :
    desiredSignal sys w k = ∑ l : Fin L, inner ℂ (sys.h l k) (w l k) := by
  unfold desiredSignal crossResponse; rfl

/-- Multi-user interference power `∑_{i ≠ k} ‖∑_{l=1}^L ⟪h_{l,k}, w_{l,i}⟫‖^2` at user `k`. -/
def interferencePower {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, ‖crossResponse sys w k i‖ ^ 2

lemma interferencePower_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) :
    interferencePower sys w k = ∑ i ∈ Finset.univ.erase k, ‖crossResponse sys w k i‖ ^ 2 := by
  unfold interferencePower; rfl

/-- Received signal-to-interference-plus-noise ratio at user `k`. -/
def sinr {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) : ℝ :=
  ‖desiredSignal sys w k‖ ^ 2 / (interferencePower sys w k + sys.sigmaSq k)

lemma sinr_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l)))
    (k : Fin K) :
    sinr sys w k = ‖desiredSignal sys w k‖ ^ 2 / (interferencePower sys w k + sys.sigmaSq k) := by
  unfold sinr; rfl

/-- Total radiated transmit power `∑_{k=1}^K ‖w_{l,k}‖^2` at RRH `l`. -/
def rrhTransmitPowerNormSq {L K : ℕ} {N : Fin L → ℕ}
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)))
    (l : Fin L) : ℝ :=
  ∑ k : Fin K, ‖w l k‖ ^ 2

lemma rrhTransmitPowerNormSq_def {L K : ℕ} {N : Fin L → ℕ}
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (N l)))
    (l : Fin L) :
    rrhTransmitPowerNormSq w l = ∑ k : Fin K, ‖w l k‖ ^ 2 := by
  unfold rrhTransmitPowerNormSq; rfl

/-- Power consumption of RRH `l` in the transmitting state expressed with association weights
`b_{l,k}`. -/
def rrhPowerTra {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) (l : Fin L) : ℝ :=
  sys.PCir l + (1 / sys.eta l) * ∑ k : Fin K, phi.b l k * ‖phi.w l k‖ ^ 2

lemma rrhPowerTra_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) (l : Fin L) :
    rrhPowerTra sys phi l =
      sys.PCir l + (1 / sys.eta l) * ∑ k : Fin K, phi.b l k * ‖phi.w l k‖ ^ 2 := by
  unfold rrhPowerTra; rfl

/-- Simplified transmitting power `P_l^{CIR} + (1/η_l) ∑_k ‖w_{l,k}‖^2` of RRH `l`. -/
def rrhPowerTraSimplified {L K : ℕ} (sys : CRANSystem L K)
    (phi : NetworkConfig sys) (l : Fin L) : ℝ :=
  sys.PCir l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l

lemma rrhPowerTraSimplified_def {L K : ℕ} (sys : CRANSystem L K)
    (phi : NetworkConfig sys) (l : Fin L) :
    rrhPowerTraSimplified sys phi l =
      sys.PCir l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l := by
  unfold rrhPowerTraSimplified; rfl

/-- Total power consumption `a_l P_l^{TRA} + (1 - a_l) P_l^{SLP}` of RRH `l`. -/
def rrhPower {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) (l : Fin L) : ℝ :=
  phi.a l * rrhPowerTra sys phi l + (1 - phi.a l) * sys.PSlp l

lemma rrhPower_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) (l : Fin L) :
    rrhPower sys phi l = phi.a l * rrhPowerTra sys phi l + (1 - phi.a l) * sys.PSlp l := by
  unfold rrhPower; rfl

/-- Simplified total power consumption `P_l^{SLP} + a_l P_l^{CMS} + (1/η_l) ∑_k ‖w_{l,k}‖^2`
of RRH `l`. -/
def rrhPowerSimplified {L K : ℕ} (sys : CRANSystem L K)
    (phi : NetworkConfig sys) (l : Fin L) : ℝ :=
  sys.PSlp l + phi.a l * sys.pCMS l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l

lemma rrhPowerSimplified_def {L K : ℕ} (sys : CRANSystem L K)
    (phi : NetworkConfig sys) (l : Fin L) :
    rrhPowerSimplified sys phi l =
      sys.PSlp l + phi.a l * sys.pCMS l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l := by
  unfold rrhPowerSimplified; rfl

/-- Network power consumption objective omitting the constant sleep offset `∑_l P_l^{SLP}`. -/
def networkPowerObjective {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : ℝ :=
  ∑ l : Fin L, (phi.a l * sys.pCMS l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l)

lemma networkPowerObjective_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    networkPowerObjective sys phi =
      ∑ l : Fin L, (phi.a l * sys.pCMS l + (1 / sys.eta l) * rrhTransmitPowerNormSq phi.w l) := by
  unfold networkPowerObjective; rfl

/-- Regularized objective `F(Φ) + (ζ / (L · K)) ∑_l ∑_k b_{l,k}` of the reformulated MI-SOCP
and its continuous relaxation. -/
def refObjective {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : ℝ :=
  networkPowerObjective sys phi +
    (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k

lemma refObjective_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    refObjective sys phi =
      networkPowerObjective sys phi +
        (sys.zeta / ((L : ℝ) * (K : ℝ))) * ∑ l : Fin L, ∑ k : Fin K, phi.b l k := by
  unfold refObjective; rfl

/-- Zero-indicator logical equivalence constraints linking RRH activity `a_l`, user associations
`b_{l,k}`, and beamforming vectors `w_{l,k}`. -/
def UserAssocLogical1 {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) : Prop :=
  (∀ l : Fin L, (∀ k : Fin K, phi.b l k = 0) ↔ phi.a l = 0) ∧
    (∀ (l : Fin L) (k : Fin K), phi.b l k = 0 ↔ phi.w l k = 0)

lemma userAssocLogical1_def {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) :
    UserAssocLogical1 phi ↔
      (∀ l : Fin L, (∀ k : Fin K, phi.b l k = 0) ↔ phi.a l = 0) ∧
        (∀ (l : Fin L) (k : Fin K), phi.b l k = 0 ↔ phi.w l k = 0) := by
  unfold UserAssocLogical1; rfl

/-- Active-indicator logical equivalence constraints linking RRH activity `a_l`, user
associations `b_{l,k}`, and nonzero beamforming vectors `w_{l,k}`. -/
def UserAssocLogical2 {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) : Prop :=
  (∀ l : Fin L, (∃ k : Fin K, phi.b l k ≠ 0) ↔ phi.a l = 1) ∧
    (∀ (l : Fin L) (k : Fin K), phi.b l k = 1 ↔ phi.w l k ≠ 0)

lemma userAssocLogical2_def {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) :
    UserAssocLogical2 phi ↔
      (∀ l : Fin L, (∃ k : Fin K, phi.b l k ≠ 0) ↔ phi.a l = 1) ∧
        (∀ (l : Fin L) (k : Fin K), phi.b l k = 1 ↔ phi.w l k ≠ 0) := by
  unfold UserAssocLogical2; rfl

/-- Binary constraints `a_l ∈ {0, 1}` and `b_{l,k} ∈ {0, 1}`. -/
def IsBinaryState {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) : Prop :=
  (∀ l : Fin L, phi.a l = 0 ∨ phi.a l = 1) ∧
    (∀ (l : Fin L) (k : Fin K), phi.b l k = 0 ∨ phi.b l k = 1)

lemma isBinaryState_def {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) :
    IsBinaryState phi ↔
      (∀ l : Fin L, phi.a l = 0 ∨ phi.a l = 1) ∧
        (∀ (l : Fin L) (k : Fin K), phi.b l k = 0 ∨ phi.b l k = 1) := by
  unfold IsBinaryState; rfl

/-- Continuous relaxation box constraints `a_l ∈ [0, 1]` and `b_{l,k} ∈ [0, 1]`. -/
def IsRelaxedState {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) : Prop :=
  (∀ l : Fin L, phi.a l ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ (l : Fin L) (k : Fin K), phi.b l k ∈ Set.Icc (0 : ℝ) 1)

lemma isRelaxedState_def {L K : ℕ} {sys : CRANSystem L K} (phi : NetworkConfig sys) :
    IsRelaxedState phi ↔
      (∀ l : Fin L, phi.a l ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ (l : Fin L) (k : Fin K), phi.b l k ∈ Set.Icc (0 : ℝ) 1) := by
  unfold IsRelaxedState; rfl

/-- User quality-of-service constraints `SINR_k ≥ γ_k` for all mobile users. -/
def SatisfiesSINR {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) : Prop :=
  ∀ k : Fin K, sys.gamma k ≤ sinr sys w k

lemma satisfiesSINR_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    SatisfiesSINR sys w ↔ ∀ k : Fin K, sys.gamma k ≤ sinr sys w k := by
  unfold SatisfiesSINR; rfl

/-- Second-order cone quality-of-service constraints requiring
`√(interference + σ_k^2) ≤ (1 / √γ_k) Re(desiredSignal)` and zero imaginary part of the
desired signal for every mobile user. -/
def SatisfiesSOC {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) : Prop :=
  (∀ k : Fin K,
    Real.sqrt (interferencePower sys w k + sys.sigmaSq k) ≤
      (1 / Real.sqrt (sys.gamma k)) * (desiredSignal sys w k).re) ∧
    (∀ k : Fin K, (desiredSignal sys w k).im = 0)

lemma satisfiesSOC_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    SatisfiesSOC sys w ↔
      (∀ k : Fin K,
        Real.sqrt (interferencePower sys w k + sys.sigmaSq k) ≤
          (1 / Real.sqrt (sys.gamma k)) * (desiredSignal sys w k).re) ∧
        (∀ k : Fin K, (desiredSignal sys w k).im = 0) := by
  unfold SatisfiesSOC; rfl

/-- Per-RRH maximum transmit power constraint `∑_k ‖w_{l,k}‖^2 ≤ P_l^{MAX}`. -/
def SatisfiesMaxPower {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) : Prop :=
  ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ sys.PMax l

lemma satisfiesMaxPower_def {L K : ℕ} (sys : CRANSystem L K)
    (w : (l : Fin L) → Fin K → EuclideanSpace ℂ (Fin (sys.N l))) :
    SatisfiesMaxPower sys w ↔ ∀ l : Fin L, rrhTransmitPowerNormSq w l ≤ sys.PMax l := by
  unfold SatisfiesMaxPower; rfl

/-- Primal fronthaul capacity constraint `∑_k b_{l,k} ≤ C_l` for each RRH. -/
def SatisfiesFronthaulPri {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  ∀ l : Fin L, ∑ k : Fin K, phi.b l k ≤ (sys.C l : ℝ)

lemma satisfiesFronthaulPri_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    SatisfiesFronthaulPri sys phi ↔ ∀ l : Fin L, ∑ k : Fin K, phi.b l k ≤ (sys.C l : ℝ) := by
  unfold SatisfiesFronthaulPri; rfl

/-- Reformulated fronthaul capacity constraint `∑_k b_{l,k} ≤ a_l C_l` for each RRH. -/
def SatisfiesFronthaulRef {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  ∀ l : Fin L, ∑ k : Fin K, phi.b l k ≤ phi.a l * (sys.C l : ℝ)

lemma satisfiesFronthaulRef_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    SatisfiesFronthaulRef sys phi ↔
      ∀ l : Fin L, ∑ k : Fin K, phi.b l k ≤ phi.a l * (sys.C l : ℝ) := by
  unfold SatisfiesFronthaulRef; rfl

/-- Big-M beamforming-association coupling constraint `‖w_{l,k}‖ ≤ b_{l,k} √(P_l^{MAX})`. -/
def SatisfiesBigMPower {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  ∀ (l : Fin L) (k : Fin K), ‖phi.w l k‖ ≤ phi.b l k * Real.sqrt (sys.PMax l)

lemma satisfiesBigMPower_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    SatisfiesBigMPower sys phi ↔
      ∀ (l : Fin L) (k : Fin K), ‖phi.w l k‖ ≤ phi.b l k * Real.sqrt (sys.PMax l) := by
  unfold SatisfiesBigMPower; rfl

/-- Feasible set of the primal mixed-integer nonlinear program. -/
def FeasiblePri {L K : ℕ} (sys : CRANSystem L K) : Set (NetworkConfig sys) :=
  {phi | SatisfiesSINR sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
    SatisfiesFronthaulPri sys phi ∧ UserAssocLogical1 phi ∧ IsBinaryState phi}

lemma mem_feasiblePri_iff {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    phi ∈ FeasiblePri sys ↔
      SatisfiesSINR sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
        SatisfiesFronthaulPri sys phi ∧ UserAssocLogical1 phi ∧ IsBinaryState phi := by
  unfold FeasiblePri; rfl

/-- Feasible set of the reformulated mixed-integer second-order cone program. -/
def FeasibleRef {L K : ℕ} (sys : CRANSystem L K) : Set (NetworkConfig sys) :=
  {phi | SatisfiesSOC sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
    SatisfiesFronthaulRef sys phi ∧ SatisfiesBigMPower sys phi ∧ IsBinaryState phi}

lemma mem_feasibleRef_iff {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    phi ∈ FeasibleRef sys ↔
      SatisfiesSOC sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
        SatisfiesFronthaulRef sys phi ∧ SatisfiesBigMPower sys phi ∧ IsBinaryState phi := by
  unfold FeasibleRef; rfl

/-- Feasible set of the continuous relaxation obtained by relaxing binary constraints to
`[0, 1]`. -/
def FeasibleCon {L K : ℕ} (sys : CRANSystem L K) : Set (NetworkConfig sys) :=
  {phi | SatisfiesSOC sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
    SatisfiesFronthaulRef sys phi ∧ SatisfiesBigMPower sys phi ∧ IsRelaxedState phi}

lemma mem_feasibleCon_iff {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    phi ∈ FeasibleCon sys ↔
      SatisfiesSOC sys phi.w ∧ SatisfiesMaxPower sys phi.w ∧
        SatisfiesFronthaulRef sys phi ∧ SatisfiesBigMPower sys phi ∧ IsRelaxedState phi := by
  unfold FeasibleCon; rfl

/-- Global optimality predicate for the primal mixed-integer nonlinear program. -/
def IsOptimalPri {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  phi ∈ FeasiblePri sys ∧ IsMinOn (networkPowerObjective sys) (FeasiblePri sys) phi

lemma isOptimalPri_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    IsOptimalPri sys phi ↔
      phi ∈ FeasiblePri sys ∧ IsMinOn (networkPowerObjective sys) (FeasiblePri sys) phi := by
  unfold IsOptimalPri; rfl

/-- Global optimality predicate for the reformulated mixed-integer second-order cone program. -/
def IsOptimalRef {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  phi ∈ FeasibleRef sys ∧ IsMinOn (refObjective sys) (FeasibleRef sys) phi

lemma isOptimalRef_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    IsOptimalRef sys phi ↔
      phi ∈ FeasibleRef sys ∧ IsMinOn (refObjective sys) (FeasibleRef sys) phi := by
  unfold IsOptimalRef; rfl

/-- Global optimality predicate for the continuous relaxation. -/
def IsOptimalCon {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) : Prop :=
  phi ∈ FeasibleCon sys ∧ IsMinOn (refObjective sys) (FeasibleCon sys) phi

lemma isOptimalCon_def {L K : ℕ} (sys : CRANSystem L K) (phi : NetworkConfig sys) :
    IsOptimalCon sys phi ↔
      phi ∈ FeasibleCon sys ∧ IsMinOn (refObjective sys) (FeasibleCon sys) phi := by
  unfold IsOptimalCon; rfl

end Papers.arxiv_1606_07241
