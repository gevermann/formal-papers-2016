module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chiarini, L. Cioletti, "Bounds on the
   Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials",
   arXiv:1603.00857 (v1), https://arxiv.org/abs/1603.00857v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1603_00857.BaseExpansionAndAmbiguity
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Closed Skorokhod Subspace $\mathscr{D}_m[0, 1]$, Banach Isometry $\Theta_m$, and Wiener Spaces

This module formalizes the closed Skorokhod subspace $\mathscr{D}_m[0, 1]$ (`SkorokhodAmbiguity`)
of càdlàg paths on $[0, 1]$ continuous off the ambiguity set $\mathscr{D}_m$, the isometric Banach
isomorphism $\Theta_m : \mathscr{D}_m[0, 1] \simeq C(\Omega_m, \mathbb{R})$ (Theorem 1),
and the Wiener-space pullback isometry $W[0, 1] \simeq W_m(\Omega_m)$ from Section 3 and Section 7
of Chiarini–Cioletti (`arXiv:1603.00857v1`).

## Main declarations

- `SkorokhodAmbiguity`, `BinarySkorokhodAmbiguity`, `leftLimit`: closed Skorokhod subspace
  $\mathscr{D}_m[0, 1]$ endowed with the uniform norm.
- `thetaFun`, `continuous_thetaFun`, `thetaMap`, `thetaInvFun`, `thetaInvMap`,
  `thetaLinearIsometryEquiv`, `binaryThetaLinearIsometryEquiv`: Banach isomorphism $\Theta_m$ and
  its binary specialization $\Theta = \Theta_2$.
- `continuous_thetaInvMap_of_fiberConst`, `thetaInvMap_branchUnitInterval_of_lt_one`,
  `thetaInvMap_branchUnitInterval_of_fiberConst`: pullback continuity and branch evaluation laws.
- `WienerSpaceIcc`, `WienerSpaceShift`, `isQuotientMap_baseExpand`, `wienerLiftCont`,
  `wienerLinearIsometryEquiv`, `binaryWienerLinearIsometryEquiv`: Wiener spaces $W[0, 1]$ and
  $W_m(\Omega_m)$ and their isometric equivalence.

## Source correspondence

Corresponds to `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 3 (ll. 531–737) and Section 7
(ll. 1001–1008).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_1603_00857

section SkorokhodAmbiguityAndTheta

/-- The closed Skorokhod subspace $\mathscr{D}_m[0, 1] \subseteq \mathcal{D}[0, 1]$ of càdlàg
functions on $[0, 1]$ that are continuous on $[0, 1] \setminus \mathscr{D}_m$. -/
structure SkorokhodAmbiguity (m : ℕ) (hm : 2 ≤ m) where
  /-- Underlying càdlàg path in `ProbabilityTheory.SkorokhodD01`. -/
  toSkorokhod : ProbabilityTheory.SkorokhodD01
  /-- Continuity at every point outside $\mathscr{D}_m$. -/
  continuousAt_of_notMem : ∀ t : unitInterval, t ∉ ambiguitySet m hm → ContinuousAt toSkorokhod t

namespace SkorokhodAmbiguity
variable {m : ℕ} {hm : 2 ≤ m}

instance instFunLike : FunLike (SkorokhodAmbiguity m hm) unitInterval ℝ where
  coe F := F.toSkorokhod
  coe_injective F G h := by cases F; cases G; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma mk_apply (F : ProbabilityTheory.SkorokhodD01)
    (hF : ∀ t : unitInterval, t ∉ ambiguitySet m hm → ContinuousAt F t) (t : unitInterval) :
    (⟨F, hF⟩ : SkorokhodAmbiguity m hm) t = F t := rfl

@[ext] lemma ext {F G : SkorokhodAmbiguity m hm} (h : ∀ t : unitInterval, F t = G t) : F = G :=
  DFunLike.ext F G h

/-- Canonical embedding of `C(unitInterval, ℝ)` into `SkorokhodAmbiguity m hm`. -/
def ofContinuous (m : ℕ) (hm : 2 ≤ m) (F : C(unitInterval, ℝ)) : SkorokhodAmbiguity m hm :=
  ⟨ProbabilityTheory.SkorokhodD01.ofContinuous F, fun _ _ ↦ F.continuous.continuousAt⟩

@[simp, grind =] lemma ofContinuous_apply (F : C(unitInterval, ℝ)) (t : unitInterval) :
    ofContinuous m hm F t = F t := rfl

/-- Constant paths in `SkorokhodAmbiguity m hm`. -/
def const (m : ℕ) (hm : 2 ≤ m) (c : ℝ) : SkorokhodAmbiguity m hm :=
  ofContinuous m hm (ContinuousMap.const unitInterval c)

@[simp, grind =] lemma const_apply (c : ℝ) (t : unitInterval) : const m hm c t = c := rfl

instance instInhabited : Inhabited (SkorokhodAmbiguity m hm) := ⟨const m hm 0⟩

instance instNontrivial : Nontrivial (SkorokhodAmbiguity m hm) :=
  ⟨const m hm 0, const m hm 1, fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0⟩

instance instZero : Zero (SkorokhodAmbiguity m hm) := ⟨⟨0, fun _ _ ↦ continuousAt_const⟩⟩

@[simp, grind =] lemma zero_apply (t : unitInterval) : (0 : SkorokhodAmbiguity m hm) t = 0 := rfl

instance instAdd : Add (SkorokhodAmbiguity m hm) := ⟨fun F G ↦ ⟨F.toSkorokhod + G.toSkorokhod,
  fun t ht ↦ (F.continuousAt_of_notMem t ht).add (G.continuousAt_of_notMem t ht)⟩⟩

@[simp, grind =] lemma add_apply (F G : SkorokhodAmbiguity m hm) (t : unitInterval) :
    (F + G) t = F t + G t := rfl

instance instNeg : Neg (SkorokhodAmbiguity m hm) :=
  ⟨fun F ↦ ⟨-F.toSkorokhod, fun t ht ↦ (F.continuousAt_of_notMem t ht).neg⟩⟩

@[simp, grind =] lemma neg_apply (F : SkorokhodAmbiguity m hm) (t : unitInterval) :
    (-F) t = -F t := rfl

instance instSub : Sub (SkorokhodAmbiguity m hm) := ⟨fun F G ↦ ⟨F.toSkorokhod - G.toSkorokhod,
  fun t ht ↦ (F.continuousAt_of_notMem t ht).sub (G.continuousAt_of_notMem t ht)⟩⟩

@[simp, grind =] lemma sub_apply (F G : SkorokhodAmbiguity m hm) (t : unitInterval) :
    (F - G) t = F t - G t := rfl

instance instSMul {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ] :
    SMul R (SkorokhodAmbiguity m hm) :=
  ⟨fun c F ↦ ⟨c • F.toSkorokhod, fun t ht ↦ (F.continuousAt_of_notMem t ht).const_smul c⟩⟩

@[simp, grind =] lemma smul_apply {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ]
    (c : R) (F : SkorokhodAmbiguity m hm) (t : unitInterval) : (c • F) t = c • F t := rfl

instance instAddCommGroup : AddCommGroup (SkorokhodAmbiguity m hm) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (SkorokhodAmbiguity m hm) :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Uniform norm $\|F\|_\infty = \sup_{t \in [0, 1]} |F(t)|$ on `SkorokhodAmbiguity m hm`. -/
noncomputable instance instNorm : Norm (SkorokhodAmbiguity m hm) where
  norm F := ⨆ t : unitInterval, |F t|

lemma norm_def (F : SkorokhodAmbiguity m hm) : ‖F‖ = ⨆ t : unitInterval, |F t| := rfl

lemma bddAbove_range_abs (F : SkorokhodAmbiguity m hm) :
    BddAbove (Set.range fun t : unitInterval ↦ |F t|) :=
  let ⟨B, hB⟩ := F.toSkorokhod.isCadlag.exists_abs_le; ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩

theorem abs_apply_le_norm (F : SkorokhodAmbiguity m hm) (t : unitInterval) : |F t| ≤ ‖F‖ :=
  le_ciSup (bddAbove_range_abs F) t

theorem norm_le_iff {F : SkorokhodAmbiguity m hm} {C : ℝ} (hC : 0 ≤ C) :
    ‖F‖ ≤ C ↔ ∀ t : unitInterval, |F t| ≤ C :=
  ⟨fun h t ↦ (abs_apply_le_norm F t).trans h, fun h ↦ Real.iSup_le h hC⟩

/-- Distance induced by the uniform norm on `SkorokhodAmbiguity m hm`. -/
noncomputable instance instDist : Dist (SkorokhodAmbiguity m hm) where dist F G := ‖F - G‖

lemma dist_def (F G : SkorokhodAmbiguity m hm) : dist F G = ‖F - G‖ := rfl

lemma norm_nonneg' (F : SkorokhodAmbiguity m hm) : 0 ≤ ‖F‖ :=
  (abs_nonneg (F 0)).trans (abs_apply_le_norm F 0)

private lemma norm_neg_eq (F : SkorokhodAmbiguity m hm) : ‖-F‖ = ‖F‖ := by
  change (⨆ t : unitInterval, |(-F) t|) = ⨆ t : unitInterval, |F t|
  congr 1; ext t; rw [neg_apply, abs_neg]

private lemma norm_add_le' (F G : SkorokhodAmbiguity m hm) : ‖F + G‖ ≤ ‖F‖ + ‖G‖ :=
  (norm_le_iff (add_nonneg (norm_nonneg' F) (norm_nonneg' G))).mpr fun t ↦ by
    rw [add_apply]
    exact (abs_add_le (F t) (G t)).trans
      (add_le_add (abs_apply_le_norm F t) (abs_apply_le_norm G t))

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SkorokhodAmbiguity m hm) where
  dist_self F := by
    rw [dist_def, sub_self]
    change (⨆ t : unitInterval, |(0 : SkorokhodAmbiguity m hm) t|) = 0
    simp only [zero_apply, abs_zero, ciSup_const]
  dist_comm F G := by
    rw [dist_def, dist_def, show F - G = -(G - F) from (neg_sub G F).symm, norm_neg_eq]
  dist_triangle F G H := by
    rw [dist_def, dist_def, dist_def, show F - H = (F - G) + (G - H) from by abel]
    exact norm_add_le' (F - G) (G - H)
  edist_dist _ _ := rfl
  dist_eq F G := by
    rw [dist_def, neg_add_eq_sub, show G - F = -(F - G) from (neg_sub F G).symm, norm_neg_eq]
  eq_of_dist_eq_zero {F G} h := ext fun t ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_apply_le_norm (F - G) t).trans_eq h))

noncomputable instance instNormedSpace : NormedSpace ℝ (SkorokhodAmbiguity m hm) where
  norm_smul_le c F := by
    change (⨆ t : unitInterval, |(c • F) t|) ≤ ‖c‖ * ⨆ t : unitInterval, |F t|
    simp_rw [smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (fun t : unitInterval ↦ |F t|)).ge

end SkorokhodAmbiguity

/-- The binary ambiguity Skorokhod space $\mathscr{D}[0, 1] = \mathscr{D}_2[0, 1]$. -/
abbrev BinarySkorokhodAmbiguity : Type := SkorokhodAmbiguity 2 (by norm_num)

private lemma neBot_nhdsLT_unitInterval {s : unitInterval} (hs : 0 < s) : NeBot (𝓝[<] s) := by
  rw [Filter.neBot_iff]; intro hbot
  have hmem : ∅ ∈ 𝓝[<] s := hbot ▸ Filter.mem_bot
  rw [Metric.mem_nhdsWithin_iff] at hmem; rcases hmem with ⟨δ, hδ, hsub⟩
  let r : unitInterval := ⟨max ((s : ℝ) / 2) ((s : ℝ) - δ / 2),
    le_max_of_le_left (div_nonneg s.2.1 zero_le_two),
    max_le (by linarith [s.2.2]) (by linarith [s.2.2])⟩
  have hr_lt : r < s :=
    Subtype.coe_lt_coe.mp (max_lt (half_lt_self (hs : (0 : ℝ) < s)) (sub_lt_self _ (half_pos hδ)))
  have hball : r ∈ Metric.ball s δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hr_lt))]
    linarith [le_max_right ((s : ℝ) / 2) ((s : ℝ) - δ / 2)]
  exact hsub ⟨hball, hr_lt⟩

private lemma exists_mem_Ioo_unitInterval {a b : unitInterval} (hab : a < b)
    {U : Set unitInterval} (hU : U ∈ 𝓝[<] b) : ∃ r : unitInterval, a < r ∧ r < b ∧ r ∈ U := by
  have : NeBot (𝓝[<] b) := neBot_nhdsLT_unitInterval (lt_of_le_of_lt a.2.1 hab)
  have hmem : {r : unitInterval | a < r} ∩ U ∈ 𝓝[<] b :=
    inter_mem (nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds hab)) hU
  rcases Filter.nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin) with ⟨r, ⟨har, hrU⟩, hrb⟩
  exact ⟨r, har, hrb, hrU⟩

/-- Left limit of a càdlàg path $F \in \mathcal{D}[0, 1]$ at $s > 0$. -/
noncomputable def leftLimit (F : ProbabilityTheory.SkorokhodD01) {s : unitInterval} (hs : 0 < s) :
    ℝ :=
  Classical.choose (F.isCadlag.exists_tendsto_nhdsLT hs)

lemma tendsto_nhdsLT_leftLimit (F : ProbabilityTheory.SkorokhodD01)
    {s : unitInterval} (hs : 0 < s) : Tendsto F (𝓝[<] s) (𝓝 (leftLimit F hs)) :=
  Classical.choose_spec (F.isCadlag.exists_tendsto_nhdsLT hs)

lemma eq_leftLimit_of_tendsto {F : ProbabilityTheory.SkorokhodD01}
    {s : unitInterval} (hs : 0 < s) {L : ℝ} (hL : Tendsto F (𝓝[<] s) (𝓝 L)) :
    L = leftLimit F hs :=
  have : NeBot (𝓝[<] s) := neBot_nhdsLT_unitInterval hs
  tendsto_nhds_unique hL (tendsto_nhdsLT_leftLimit F hs)

private lemma leftLimit_add (F G : ProbabilityTheory.SkorokhodD01) {s : unitInterval} (hs : 0 < s) :
    leftLimit (F + G) hs = leftLimit F hs + leftLimit G hs := (eq_leftLimit_of_tendsto hs
  ((tendsto_nhdsLT_leftLimit F hs).add (tendsto_nhdsLT_leftLimit G hs))).symm

private lemma leftLimit_smul (c : ℝ) (F : ProbabilityTheory.SkorokhodD01)
    {s : unitInterval} (hs : 0 < s) : leftLimit (c • F) hs = c * leftLimit F hs :=
  (eq_leftLimit_of_tendsto hs ((tendsto_nhdsLT_leftLimit F hs).const_smul c)).symm

private lemma abs_leftLimit_le_norm {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {s : unitInterval} (hs : 0 < s) : |leftLimit F.toSkorokhod hs| ≤ ‖F‖ :=
  have : NeBot (𝓝[<] s) := neBot_nhdsLT_unitInterval hs
  le_of_tendsto (tendsto_nhdsLT_leftLimit F.toSkorokhod hs).abs
    (Eventually.of_forall fun t ↦ F.abs_apply_le_norm t)

private lemma leftLimit_eq_of_continuousAt {F : ProbabilityTheory.SkorokhodD01}
    {s : unitInterval} (hs : 0 < s) (hcont : ContinuousAt F s) : leftLimit F hs = F s :=
  (eq_leftLimit_of_tendsto hs (hcont.tendsto.mono_left nhdsWithin_le_nhds)).symm

/-- The canonical evaluation map $\Theta_m(F) : \Omega_m \to \mathbb{R}$ sending
$F \in \mathscr{D}_m[0, 1]$ to the continuous observable on $\Omega_m$. -/
noncomputable def thetaFun (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm)
    (x : ShiftSpace m) : ℝ := by
  classical
  exact if hx : baseExpand m hm x ∈ ambiguitySet m hm then
    if x = upperLift m hm (baseExpand m hm x) then F (baseExpand m hm x)
    else leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hx)
  else F (baseExpand m hm x)

@[simp] lemma thetaFun_of_notMem {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {x : ShiftSpace m} (hx : baseExpand m hm x ∉ ambiguitySet m hm) :
    thetaFun m hm F x = F (baseExpand m hm x) := by
  classical
  rw [thetaFun, dite_eq_right hx]

@[simp] lemma thetaFun_upperLift {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    (s : unitInterval) : thetaFun m hm F (upperLift m hm s) = F s := by
  classical
  by_cases hs : s ∈ ambiguitySet m hm
  · have hmem : baseExpand m hm (upperLift m hm s) ∈ ambiguitySet m hm := by
      rwa [baseExpand_upperLift]
    rw [thetaFun, dite_eq_left hmem, ite_eq_left (by rw [baseExpand_upperLift]),
      baseExpand_upperLift]
  · rw [thetaFun_of_notMem F (by rwa [baseExpand_upperLift]), baseExpand_upperLift]

lemma thetaFun_lowerLift_of_mem {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {s : unitInterval} (hs : s ∈ ambiguitySet m hm) :
    thetaFun m hm F (lowerLift m hm s) = leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hs) := by
  classical
  have hmem : baseExpand m hm (lowerLift m hm s) ∈ ambiguitySet m hm := by
    rwa [baseExpand_lowerLift]
  have hne : lowerLift m hm s ≠ upperLift m hm (baseExpand m hm (lowerLift m hm s)) := by
    rw [baseExpand_lowerLift]
    exact (lexLt_iff_firstDiff.mp (lexLt_lowerLift_upperLift_of_mem hs)).1
  rw [thetaFun, dite_eq_left hmem, ite_eq_right hne]; congr 1; simp only [baseExpand_lowerLift]

lemma tendsto_thetaFun_lowerLift_of_mem {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {s : unitInterval} (hs : s ∈ ambiguitySet m hm) :
    Tendsto F (𝓝[<] s) (𝓝 (thetaFun m hm F (lowerLift m hm s))) := by
  rw [thetaFun_lowerLift_of_mem F hs]; exact tendsto_nhdsLT_leftLimit F.toSkorokhod _

private lemma eq_lifts_of_lexLt {m : ℕ} {hm : 2 ≤ m} {x y : ShiftSpace m}
    (hxy_eq : baseExpand m hm x = baseExpand m hm y) (hlt : lexLt x y) :
    x = lowerLift m hm (baseExpand m hm x) ∧ y = upperLift m hm (baseExpand m hm y) := by
  have hs : baseExpand m hm x ∈ ambiguitySet m hm :=
    ⟨x, y, (lexLt_iff_firstDiff.mp hlt).1, rfl, hxy_eq.symm⟩
  have hx : x ∈ baseExpand m hm ⁻¹' {baseExpand m hm x} := rfl
  have hy : y ∈ baseExpand m hm ⁻¹' {baseExpand m hm x} := hxy_eq.symm
  rw [preimage_baseExpand_eq_of_mem hs, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with hx_l | hx_u <;> rcases hy with hy_l | hy_u
  · exact False.elim (lexLt_irrefl _ (hx_l.trans hy_l.symm ▸ hlt))
  · exact ⟨hx_l, hy_u.trans (congrArg (upperLift m hm) hxy_eq)⟩
  · exact False.elim (lexLt_asymm hlt (hx_u ▸ hy_l ▸ lexLt_lowerLift_upperLift_of_mem hs))
  · exact False.elim (lexLt_irrefl _ (hx_u.trans hy_u.symm ▸ hlt))

lemma thetaFun_of_lexLt {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {x y : ShiftSpace m} (hxy_eq : baseExpand m hm x = baseExpand m hm y) (hlt : lexLt x y) :
    thetaFun m hm F x = leftLimit F.toSkorokhod
      (pos_of_mem_ambiguitySet ⟨x, y, (lexLt_iff_firstDiff.mp hlt).1, rfl, hxy_eq.symm⟩) := by
  have hs : baseExpand m hm x ∈ ambiguitySet m hm :=
    ⟨x, y, (lexLt_iff_firstDiff.mp hlt).1, rfl, hxy_eq.symm⟩
  calc thetaFun m hm F x = thetaFun m hm F (lowerLift m hm (baseExpand m hm x)) :=
        congrArg _ (eq_lifts_of_lexLt hxy_eq hlt).1
    _ = leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hs) := thetaFun_lowerLift_of_mem F hs

lemma thetaFun_of_lexGt {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {x y : ShiftSpace m} (hxy_eq : baseExpand m hm x = baseExpand m hm y) (hlt : lexLt x y) :
    thetaFun m hm F y = F (baseExpand m hm y) := by
  conv_lhs => rw [(eq_lifts_of_lexLt hxy_eq hlt).2]
  exact thetaFun_upperLift F (baseExpand m hm y)

@[simp] lemma thetaFun_constZero (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (F : SkorokhodAmbiguity m hm) : thetaFun m hm F (constZero m) = F 0 := by
  rw [thetaFun_of_notMem F (by rw [baseExpand_constZero m hm]; exact notMem_ambiguitySet_zero m hm),
    baseExpand_constZero m hm]

@[simp] lemma thetaFun_constLast (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (F : SkorokhodAmbiguity m hm) : thetaFun m hm F (constLast m) = F 1 := by
  rw [thetaFun_of_notMem F (by rw [baseExpand_constLast m hm]; exact notMem_ambiguitySet_one m hm),
    baseExpand_constLast m hm]

private lemma thetaFun_cases {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    (x : ShiftSpace m) :
    thetaFun m hm F x = F (baseExpand m hm x) ∨
      ∃ hs : baseExpand m hm x ∈ ambiguitySet m hm, x = lowerLift m hm (baseExpand m hm x) ∧
        thetaFun m hm F x = leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hs) := by
  by_cases hs : baseExpand m hm x ∈ ambiguitySet m hm
  · have hx_mem : x ∈ baseExpand m hm ⁻¹' {baseExpand m hm x} := rfl
    rw [preimage_baseExpand_eq_of_mem hs, mem_insert_iff, mem_singleton_iff] at hx_mem
    rcases hx_mem with hx_low | hx_up
    · refine Or.inr ⟨hs, hx_low, ?_⟩; nth_rw 1 [hx_low]; exact thetaFun_lowerLift_of_mem F hs
    · exact Or.inl (by nth_rw 1 [hx_up]; exact thetaFun_upperLift F (baseExpand m hm x))
  · exact Or.inl (thetaFun_of_notMem F hs)

lemma thetaFun_of_continuousAt {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm)
    {x : ShiftSpace m} (hcont : ContinuousAt F (baseExpand m hm x)) :
    thetaFun m hm F x = F (baseExpand m hm x) :=
  (thetaFun_cases F x).elim id fun ⟨_, _, h⟩ ↦ h ▸ leftLimit_eq_of_continuousAt _ hcont

lemma thetaFun_add {m : ℕ} {hm : 2 ≤ m} (F G : SkorokhodAmbiguity m hm) (x : ShiftSpace m) :
    thetaFun m hm (F + G) x = thetaFun m hm F x + thetaFun m hm G x := by
  classical
  by_cases hs : baseExpand m hm x ∈ ambiguitySet m hm
  · by_cases hx : x = upperLift m hm (baseExpand m hm x)
    · rw [thetaFun, dite_eq_left hs, ite_eq_left hx,
        thetaFun, dite_eq_left hs, ite_eq_left hx,
        thetaFun, dite_eq_left hs, ite_eq_left hx, SkorokhodAmbiguity.add_apply]
    · rw [thetaFun, dite_eq_left hs, ite_eq_right hx,
        thetaFun, dite_eq_left hs, ite_eq_right hx,
        thetaFun, dite_eq_left hs, ite_eq_right hx]
      exact leftLimit_add F.toSkorokhod G.toSkorokhod (pos_of_mem_ambiguitySet hs)
  · rw [thetaFun_of_notMem _ hs, thetaFun_of_notMem _ hs, thetaFun_of_notMem _ hs,
      SkorokhodAmbiguity.add_apply]

lemma thetaFun_smul {m : ℕ} {hm : 2 ≤ m} (c : ℝ) (F : SkorokhodAmbiguity m hm) (x : ShiftSpace m) :
    thetaFun m hm (c • F) x = c * thetaFun m hm F x := by
  classical
  by_cases hs : baseExpand m hm x ∈ ambiguitySet m hm
  · by_cases hx : x = upperLift m hm (baseExpand m hm x)
    · rw [thetaFun, dite_eq_left hs, ite_eq_left hx,
        thetaFun, dite_eq_left hs, ite_eq_left hx, SkorokhodAmbiguity.smul_apply, smul_eq_mul]
    · rw [thetaFun, dite_eq_left hs, ite_eq_right hx,
        thetaFun, dite_eq_left hs, ite_eq_right hx]
      exact leftLimit_smul c F.toSkorokhod (pos_of_mem_ambiguitySet hs)
  · rw [thetaFun_of_notMem _ hs, thetaFun_of_notMem _ hs, SkorokhodAmbiguity.smul_apply,
      smul_eq_mul]

lemma abs_thetaFun_le_norm {m : ℕ} {hm : 2 ≤ m} (F : SkorokhodAmbiguity m hm) (x : ShiftSpace m) :
    |thetaFun m hm F x| ≤ ‖F‖ :=
  (thetaFun_cases F x).elim (fun h ↦ h ▸ F.abs_apply_le_norm _)
    fun ⟨_, _, h⟩ ↦ h ▸ abs_leftLimit_le_norm F _

private lemma abs_thetaFun_sub_lt_of_forall_Ioo {m : ℕ} {hm : 2 ≤ m}
    (F : SkorokhodAmbiguity m hm) {z : ShiftSpace m} {L ε : ℝ} (hε : 0 < ε) {u : unitInterval}
    (hu : u < baseExpand m hm z) (hF_z : |F (baseExpand m hm z) - L| < ε / 2)
    (hF_open : ∀ r : unitInterval, u < r → r < baseExpand m hm z → |F r - L| < ε / 2) :
    |thetaFun m hm F z - L| < ε := by
  rcases thetaFun_cases F z with hval | ⟨hzs, _, hlim⟩
  · rw [hval]; exact hF_z.trans (half_lt_self hε)
  · rw [hlim]
    obtain ⟨r, hur, hrz, hrF⟩ := exists_mem_Ioo_unitInterval hu ((Metric.tendsto_nhds.mp
      (tendsto_nhdsLT_leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hzs)) (ε / 2)
      (half_pos hε)).mono fun r hr ↦ by rwa [Real.dist_eq] at hr)
    have hrF' : |F r - leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hzs)| < ε / 2 := hrF
    have hFrL := hF_open r hur hrz; rw [abs_sub_comm] at hrF'
    linarith [abs_sub_le (leftLimit F.toSkorokhod (pos_of_mem_ambiguitySet hzs)) (F r) L]

private lemma abs_thetaFun_sub_lt_of_lt_bound {m : ℕ} {hm : 2 ≤ m}
    (F : SkorokhodAmbiguity m hm) {z : ShiftSpace m} {s : unitInterval} {L ε δ : ℝ} (hε : 0 < ε)
    (hz_lt : baseExpand m hm z < s) (hzdist : (s : ℝ) - (baseExpand m hm z : ℝ) < δ)
    (hFδ : ∀ r : unitInterval, r < s → (s : ℝ) - (r : ℝ) < δ → |F r - L| < ε / 2) :
    |thetaFun m hm F z - L| < ε := by
  have hz_F := hFδ (baseExpand m hm z) hz_lt hzdist
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := baseExpand m hm z)) with hz0 | hz_pos
  · rw [thetaFun_of_notMem F (by rw [← hz0]; exact notMem_ambiguitySet_zero m hm)]
    exact hz_F.trans (half_lt_self hε)
  · let u : unitInterval := ⟨max 0 ((s : ℝ) - δ), le_max_left _ _,
      max_le zero_le_one (by linarith [hzdist, (baseExpand m hm z).2.2])⟩
    have hz_posR : (0 : ℝ) < (baseExpand m hm z : ℝ) := Subtype.coe_lt_coe.mpr hz_pos
    have hu_lt : u < baseExpand m hm z :=
      Subtype.coe_lt_coe.mpr (max_lt hz_posR (by linarith [hzdist]))
    refine abs_thetaFun_sub_lt_of_forall_Ioo F hε hu_lt hz_F fun r hur hrz ↦
      hFδ r (hrz.trans hz_lt) ?_
    have : (s : ℝ) - δ ≤ (u : ℝ) := le_max_right _ _
    have : (u : ℝ) < (r : ℝ) := hur; linarith

private lemma abs_thetaFun_sub_lt_of_gt_bound {m : ℕ} {hm : 2 ≤ m}
    (F : SkorokhodAmbiguity m hm) {z : ShiftSpace m} {s : unitInterval} {L ε δ : ℝ} (hε : 0 < ε)
    (hsz : s < baseExpand m hm z) (hzdist : (baseExpand m hm z : ℝ) - (s : ℝ) < δ)
    (hFδ : ∀ r : unitInterval, s < r → (r : ℝ) - (s : ℝ) < δ → |F r - L| < ε / 2) :
    |thetaFun m hm F z - L| < ε :=
  abs_thetaFun_sub_lt_of_forall_Ioo F hε hsz (hFδ _ hsz hzdist) fun r hsr hrz ↦
    hFδ r hsr (by have : (r : ℝ) < (baseExpand m hm z : ℝ) := hrz; linarith)

/-- Continuity of $\Theta_m(F)$ on $\Omega_m$ for every $F \in \mathscr{D}_m[0, 1]$. -/
theorem continuous_thetaFun (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm) :
    Continuous (thetaFun m hm F) := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set s := baseExpand m hm x
  have ht_nhds : ∀ δ > 0, ∀ᶠ z in 𝓝 x, |(baseExpand m hm z : ℝ) - (s : ℝ)| < δ := fun δ hδ ↦ by
    simpa [Subtype.dist_eq, Real.dist_eq, s] using
      Metric.tendsto_nhds.mp (continuous_baseExpand m hm).continuousAt.tendsto δ hδ
  have hdist_lt : ∀ {a b : unitInterval} {δ : ℝ}, a < b → (b : ℝ) - (a : ℝ) < δ → dist a b < δ :=
    fun hab h ↦ by rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab))]
  by_cases hs : s ∈ ambiguitySet m hm
  · have hpair := preimage_baseExpand_eq_of_mem hs
    have hx_mem : x ∈ baseExpand m hm ⁻¹' {s} := rfl
    rw [hpair, mem_insert_iff, mem_singleton_iff] at hx_mem
    set N := PiNat.firstDiff (lowerLift m hm s).1 (upperLift m hm s).1
    have hfd_ne := PiNat.apply_firstDiff_ne (fun h ↦
      (lexLt_iff_firstDiff.mp (lexLt_lowerLift_upperLift_of_mem hs)).1 (Subtype.ext h))
    rcases hx_mem with hx_eq | hx_eq
    · obtain ⟨δ, hδ, hFδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_thetaFun_lowerLift_of_mem F hs) (ε / 2) (half_pos hε)
      filter_upwards [by rw [hx_eq]; exact cylinder_mem_nhds (lowerLift m hm s) (N + 1),
        ht_nhds δ hδ] with z hzc hzdist
      change |thetaFun m hm F z - thetaFun m hm F x| < ε; rw [hx_eq]
      rcases eq_or_lt_of_le (baseExpand_le_of_cylinder_lowerLift hs hzc) with hzs | hz_lt
      · have hz_mem : z ∈ baseExpand m hm ⁻¹' {s} := hzs
        rw [hpair, mem_insert_iff, mem_singleton_iff] at hz_mem
        rcases hz_mem with rfl | rfl
        · simp [hε]
        · exact False.elim (hfd_ne (hzc N (Nat.lt_succ_self N)).symm)
      · exact abs_thetaFun_sub_lt_of_lt_bound (δ := δ) F hε hz_lt
          (by linarith [(abs_lt.mp hzdist).1]) fun r hrs hsr ↦ hFδ hrs (hdist_lt hrs hsr)
    · obtain ⟨δ, hδ, hFδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (F.toSkorokhod.isCadlag.tendsto_nhdsGT (lt_one_of_mem_ambiguitySet hs))
        (ε / 2) (half_pos hε)
      filter_upwards [by rw [hx_eq]; exact cylinder_mem_nhds (upperLift m hm s) (N + 1),
        ht_nhds δ hδ] with z hzc hzdist
      change |thetaFun m hm F z - thetaFun m hm F x| < ε; rw [hx_eq, thetaFun_upperLift]
      rcases eq_or_lt_of_le (le_baseExpand_of_cylinder_upperLift hs hzc) with hsz | hsz_lt
      · have hz_mem : z ∈ baseExpand m hm ⁻¹' {s} := hsz.symm
        rw [hpair, mem_insert_iff, mem_singleton_iff] at hz_mem
        rcases hz_mem with rfl | rfl
        · exact False.elim (hfd_ne (hzc N (Nat.lt_succ_self N)))
        · simp [thetaFun_upperLift, hε]
      · exact abs_thetaFun_sub_lt_of_gt_bound (δ := δ) F hε hsz_lt (abs_lt.mp hzdist).2
          fun r hsr hrs ↦ hFδ hsr (by rw [dist_comm]; exact hdist_lt hsr hrs)
  · obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp (F.continuousAt_of_notMem s hs)
      (ε / 2) (half_pos hε)
    filter_upwards [ht_nhds δ hδ] with z hzdist
    change |thetaFun m hm F z - thetaFun m hm F x| < ε; rw [thetaFun_of_notMem F hs]
    rcases lt_trichotomy (baseExpand m hm z) s with hz_lt | hzs | hsz
    · exact abs_thetaFun_sub_lt_of_lt_bound (δ := δ) F hε hz_lt
        (by linarith [(abs_lt.mp hzdist).1]) fun r hrs hsr ↦ hFδ (hdist_lt hrs hsr)
    · rw [thetaFun_of_notMem F (hzs.symm ▸ hs), hzs, sub_self, abs_zero]; exact hε
    · exact abs_thetaFun_sub_lt_of_gt_bound (δ := δ) F hε hsz (abs_lt.mp hzdist).2
        fun r hsr hrs ↦ hFδ (by rw [dist_comm]; exact hdist_lt hsr hrs)

/-- The continuous-function operator
$\Theta_m : \mathscr{D}_m[0, 1] \to C(\Omega_m, \mathbb{R})$. -/
noncomputable def thetaMap (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm) :
    C(ShiftSpace m, ℝ) :=
  ⟨thetaFun m hm F, continuous_thetaFun m hm F⟩

@[simp, grind =] lemma thetaMap_apply (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm)
    (x : ShiftSpace m) : thetaMap m hm F x = thetaFun m hm F x := rfl

lemma thetaMap_add (m : ℕ) (hm : 2 ≤ m) (F G : SkorokhodAmbiguity m hm) :
    thetaMap m hm (F + G) = thetaMap m hm F + thetaMap m hm G := by ext x; exact thetaFun_add F G x

lemma thetaMap_smul (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (F : SkorokhodAmbiguity m hm) :
    thetaMap m hm (c • F) = c • thetaMap m hm F := by ext x; exact thetaFun_smul c F x

lemma norm_thetaMap_le (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm) :
    ‖thetaMap m hm F‖ ≤ ‖F‖ := (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun x ↦ by
  rw [Real.norm_eq_abs, thetaMap_apply]; exact abs_thetaFun_le_norm F x

/-- Pointwise inverse formula $\Theta_m^{-1}(f)(s) = f(t_m^{-1}(s)^\sharp)$ on $[0, 1]$. -/
noncomputable def thetaInvFun (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) (s : unitInterval) :
    ℝ :=
  f (upperLift m hm s)

lemma thetaInvFun_def (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) (s : unitInterval) :
    thetaInvFun m hm f s = f (upperLift m hm s) := rfl

lemma thetaInvFun_of_notMem {m : ℕ} {hm : 2 ≤ m} (f : C(ShiftSpace m, ℝ))
    {s : unitInterval} (hs : s ∉ ambiguitySet m hm) :
    thetaInvFun m hm f s = f (lowerLift m hm s) := by
  rw [thetaInvFun_def, lowerLift_eq_upperLift_of_notMem hs]

private lemma tendsto_thetaInvFun_nhdsLT (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ))
    {s : unitInterval} (hs : 0 < s) :
    Tendsto (thetaInvFun m hm f) (𝓝[<] s) (𝓝 (f (lowerLift m hm s))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hlift⟩ := exists_delta_nhds_lowerLift_of_pos hs
    (f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  refine ⟨δ, hδ, fun r hrs hdist ↦ hlift r hrs ?_ (upperLift m hm r) (baseExpand_upperLift m hm r)⟩
  rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
    abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hrs))] at hdist

lemma thetaInvFun_isCadlag (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) :
    ProbabilityTheory.IsCadlagOnIcc (thetaInvFun m hm f) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ⟨f (lowerLift m hm s), tendsto_thetaInvFun_nhdsLT m hm f hs⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hlift⟩ := exists_delta_nhds_upperLift_of_lt_one hs
    (f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  refine ⟨δ, hδ, fun r hrs hdist ↦ hlift r hrs ?_ (upperLift m hm r) (baseExpand_upperLift m hm r)⟩
  rwa [Subtype.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hrs))] at hdist

lemma thetaInvFun_continuousAt_of_notMem (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ))
    {s : unitInterval} (hs : s ∉ ambiguitySet m hm) : ContinuousAt (thetaInvFun m hm f) s := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_cylinder_subset_nhds
    (f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ, hδ, hcyl⟩ := exists_delta_cylinder_of_notMem hs N
  rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun {r} hr ↦ ?_⟩
  rw [thetaInvFun_def, thetaInvFun_of_notMem f hs]
  exact hN (hcyl (upperLift m hm r) (by
    rw [baseExpand_upperLift]; simpa [Subtype.dist_eq, Real.dist_eq] using hr))

/-- Inverse operator $\Theta_m^{-1} : C(\Omega_m, \mathbb{R}) \to \mathscr{D}_m[0, 1]$. -/
noncomputable def thetaInvMap (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) :
    SkorokhodAmbiguity m hm :=
  ⟨⟨thetaInvFun m hm f, thetaInvFun_isCadlag m hm f⟩,
    fun _ hs ↦ thetaInvFun_continuousAt_of_notMem m hm f hs⟩

@[simp, grind =] lemma thetaInvMap_apply (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ))
    (s : unitInterval) : thetaInvMap m hm f s = f (upperLift m hm s) := rfl

lemma thetaInvMap_thetaMap (m : ℕ) (hm : 2 ≤ m) (F : SkorokhodAmbiguity m hm) :
    thetaInvMap m hm (thetaMap m hm F) = F := by ext s; exact thetaFun_upperLift F s

lemma thetaMap_thetaInvMap (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) :
    thetaMap m hm (thetaInvMap m hm f) = f := by
  ext x; set s := baseExpand m hm x
  by_cases hs : s ∈ ambiguitySet m hm
  · have hx_mem : x ∈ baseExpand m hm ⁻¹' {s} := rfl
    rw [preimage_baseExpand_eq_of_mem hs, mem_insert_iff, mem_singleton_iff] at hx_mem
    rcases hx_mem with hx_eq | hx_eq
    · rw [hx_eq, thetaMap_apply, thetaFun_lowerLift_of_mem _ hs]
      exact (eq_leftLimit_of_tendsto (pos_of_mem_ambiguitySet hs)
        (tendsto_thetaInvFun_nhdsLT m hm f (pos_of_mem_ambiguitySet hs))).symm
    · rw [hx_eq, thetaMap_apply, thetaFun_upperLift, thetaInvMap_apply]
  · rw [thetaMap_apply, thetaFun_of_notMem _ hs, thetaInvMap_apply]
    exact congrArg f (eq_upperLift_of_notMem hs rfl).symm

lemma norm_thetaInvMap_le (m : ℕ) (hm : 2 ≤ m) (f : C(ShiftSpace m, ℝ)) :
    ‖thetaInvMap m hm f‖ ≤ ‖f‖ := (SkorokhodAmbiguity.norm_le_iff (norm_nonneg f)).mpr fun s ↦ by
  rw [thetaInvMap_apply, ← Real.norm_eq_abs]; exact f.norm_coe_le_norm (upperLift m hm s)

/-- Banach-space linear isometry equivalence
$\Theta_m : \mathscr{D}_m[0, 1] \simeq_{\mathbb{R}} C(\Omega_m, \mathbb{R})$ (`2 ≤ m`). -/
noncomputable def thetaLinearIsometryEquiv (m : ℕ) (hm : 2 ≤ m) :
    SkorokhodAmbiguity m hm ≃ₗᵢ[ℝ] C(ShiftSpace m, ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := thetaMap m hm, invFun := thetaInvMap m hm, map_add' := thetaMap_add m hm,
      map_smul' := thetaMap_smul m hm, left_inv := thetaInvMap_thetaMap m hm,
      right_inv := thetaMap_thetaInvMap m hm } (norm_thetaMap_le m hm) (norm_thetaInvMap_le m hm)

@[simp, grind =] lemma thetaLinearIsometryEquiv_apply (m : ℕ) (hm : 2 ≤ m)
    (F : SkorokhodAmbiguity m hm) (x : ShiftSpace m) :
    thetaLinearIsometryEquiv m hm F x = thetaFun m hm F x := rfl

@[simp, grind =] lemma thetaLinearIsometryEquiv_symm_apply (m : ℕ) (hm : 2 ≤ m)
    (f : C(ShiftSpace m, ℝ)) (s : unitInterval) :
    (thetaLinearIsometryEquiv m hm).symm f s = f (upperLift m hm s) := rfl

/-- Completeness of the Banach space $(\mathscr{D}_m[0, 1], \|\cdot\|_\infty)$. -/
instance SkorokhodAmbiguity.instCompleteSpace (m : ℕ) (hm : 2 ≤ m) :
    CompleteSpace (SkorokhodAmbiguity m hm) :=
  ((thetaLinearIsometryEquiv m hm).toIsometryEquiv.trans
    (ContinuousMap.isometryEquivBoundedOfCompact (ShiftSpace m) ℝ)).completeSpace

/-- Binary specialization of $\Theta$:
$\mathscr{D}[0, 1] \simeq_{\mathbb{R}} C(\Omega_2, \mathbb{R})$. -/
noncomputable def binaryThetaLinearIsometryEquiv :
    BinarySkorokhodAmbiguity ≃ₗᵢ[ℝ] C(BinaryShiftSpace, ℝ) :=
  thetaLinearIsometryEquiv 2 (by norm_num)

/-- Branch evaluation formula for $\Theta_m^{-1}(f)$ at $a/m + s/m$ whenever $s < 1$. -/
theorem thetaInvMap_branchUnitInterval_of_lt_one {m : ℕ} {hm : 2 ≤ m} (f : C(ShiftSpace m, ℝ))
    (a : Fin m) {s : unitInterval} (hs : s < 1) :
    thetaInvMap m hm f (branchUnitInterval m hm a s) = f (consShift a (upperLift m hm s)) := by
  rw [thetaInvMap_apply, ← consShift_upperLift_of_lt_one a hs]

/-- If $f \in C(\Omega_m)$ is constant on $t_m$-fibers, then $\Theta_m^{-1}(f)(a/m + s/m) =
f(\mathrm{consShift}\ a\ (\mathrm{upperLift}\ s))$ holds for all $s \in [0, 1]$ ($s = 1$
included). -/
theorem thetaInvMap_branchUnitInterval_of_fiberConst {m : ℕ} {hm : 2 ≤ m} (f : C(ShiftSpace m, ℝ))
    (hfib : ∀ x y : ShiftSpace m, baseExpand m hm x = baseExpand m hm y → f x = f y)
    (a : Fin m) (s : unitInterval) :
    thetaInvMap m hm f (branchUnitInterval m hm a s) = f (consShift a (upperLift m hm s)) := by
  rw [thetaInvMap_apply]; exact hfib _ _ (by simp)

end SkorokhodAmbiguityAndTheta

section WienerSpaces

/-- Submodule of continuous functions $F \in C([0, 1], \mathbb{R})$ vanishing at $0$. -/
def wienerSubmoduleIcc : Submodule ℝ C(unitInterval, ℝ) where
  carrier := {F : C(unitInterval, ℝ) | F 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = 0; change a 0 = 0 at ha; change b 0 = 0 at hb; linarith
  smul_mem' c {a} ha := by change c * a 0 = 0; change a 0 = 0 at ha; simp [ha]

/-- The classical Wiener space $W[0, 1] = \{F \in C([0, 1], \mathbb{R}) : F(0) = 0\}$. -/
abbrev WienerSpaceIcc : Type := ↥wienerSubmoduleIcc

lemma mem_wienerSubmoduleIcc_iff {F : C(unitInterval, ℝ)} : F ∈ wienerSubmoduleIcc ↔ F 0 = 0 :=
  Iff.rfl

theorem isClosed_wienerSubmoduleIcc : IsClosed (wienerSubmoduleIcc : Set C(unitInterval, ℝ)) :=
  isClosed_eq (continuous_eval_const (0 : unitInterval)) continuous_const

instance instCompleteSpaceWienerSpaceIcc : CompleteSpace WienerSpaceIcc :=
  have : CompleteSpace C(unitInterval, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ).completeSpace
  isClosed_wienerSubmoduleIcc.completeSpace_coe

/-- Submodule of continuous functions $f \in C(\Omega_m, \mathbb{R})$ vanishing at $0^\infty$ and
constant on every $t_m$-fiber. -/
def wienerSubmoduleShift (m : ℕ) (hm : 2 ≤ m) : Submodule ℝ C(ShiftSpace m, ℝ) where
  carrier :=
    let : NeZero m := ⟨by omega⟩
    {f | f (constZero m) = 0 ∧ ∀ x y, baseExpand m hm x = baseExpand m hm y → f x = f y}
  zero_mem' := ⟨rfl, fun _ _ _ ↦ rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], fun x y hxy ↦ by simp [ha.2 x y hxy, hb.2 x y hxy]⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], fun x y hxy ↦ by simp [ha.2 x y hxy]⟩

/-- The symbolic Wiener space
$W_m(\Omega_m) = \{f \in C(\Omega_m, \mathbb{R}) : f(0^\infty) = 0,\,
t_m(x)=t_m(y) \implies f(x)=f(y)\}$. -/
abbrev WienerSpaceShift (m : ℕ) (hm : 2 ≤ m) : Type := ↥(wienerSubmoduleShift m hm)

lemma mem_wienerSubmoduleShift_iff {m : ℕ} [NeZero m] {hm : 2 ≤ m} {f : C(ShiftSpace m, ℝ)} :
    f ∈ wienerSubmoduleShift m hm ↔
      f (constZero m) = 0 ∧ ∀ x y, baseExpand m hm x = baseExpand m hm y → f x = f y := Iff.rfl

theorem isClosed_wienerSubmoduleShift (m : ℕ) (hm : 2 ≤ m) :
    IsClosed (wienerSubmoduleShift m hm : Set C(ShiftSpace m, ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  have heq : (wienerSubmoduleShift m hm : Set C(ShiftSpace m, ℝ)) =
      {f | f (constZero m) = 0} ∩
        ⋂ p : {p : ShiftSpace m × ShiftSpace m // baseExpand m hm p.1 = baseExpand m hm p.2},
          {f | f p.1.1 = f p.1.2} := by
    ext f; simp only [SetLike.mem_coe, mem_wienerSubmoduleShift_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, Subtype.forall, Prod.forall]
  rw [heq]
  exact IsClosed.inter (isClosed_eq (continuous_eval_const (constZero m)) continuous_const)
    (isClosed_iInter fun p ↦
      isClosed_eq (continuous_eval_const p.1.1) (continuous_eval_const p.1.2))

instance instCompleteSpaceWienerSpaceShift (m : ℕ) (hm : 2 ≤ m) :
    CompleteSpace (WienerSpaceShift m hm) :=
  have : CompleteSpace C(ShiftSpace m, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (ShiftSpace m) ℝ).completeSpace
  (isClosed_wienerSubmoduleShift m hm).completeSpace_coe

/-- The base-$m$ expansion $t_m : \Omega_m \to [0, 1]$ is a topological quotient map. -/
theorem isQuotientMap_baseExpand (m : ℕ) (hm : 2 ≤ m) :
    Topology.IsQuotientMap (baseExpand m hm) :=
  (continuous_baseExpand m hm).isClosedMap.isQuotientMap
    (continuous_baseExpand m hm) (baseExpand_surjective m hm)

/-- Continuity of $\Theta_m^{-1}(f)$ on all of $[0, 1]$ whenever $f \in C(\Omega_m)$ is constant on
$t_m$-fibers. -/
theorem continuous_thetaInvMap_of_fiberConst {m : ℕ} {hm : 2 ≤ m} (f : C(ShiftSpace m, ℝ))
    (hfib : ∀ x y : ShiftSpace m, baseExpand m hm x = baseExpand m hm y → f x = f y) :
    Continuous (thetaInvMap m hm f) := by
  change Continuous (fun s ↦ f (upperLift m hm s))
  rw [(isQuotientMap_baseExpand m hm).continuous_iff]
  have hcomp : (fun s ↦ f (upperLift m hm s)) ∘ baseExpand m hm = f := by
    ext x; exact hfib (upperLift m hm (baseExpand m hm x)) x (baseExpand_upperLift m hm _)
  rw [hcomp]; exact f.continuous

/-- Pullback lift of a fiber-constant continuous function $f \in W_m(\Omega_m)$ to $C([0, 1])$. -/
noncomputable def wienerLiftCont (m : ℕ) (hm : 2 ≤ m) (f : WienerSpaceShift m hm) :
    C(unitInterval, ℝ) :=
  ⟨fun s ↦ f.1 (upperLift m hm s),
    continuous_thetaInvMap_of_fiberConst f.1 (by
      have : NeZero m := ⟨by omega⟩; exact (mem_wienerSubmoduleShift_iff.mp f.2).2)⟩

/-- Isometric linear isomorphism $W[0, 1] \simeq_{\mathbb{R}} W_m(\Omega_m)$ given by
$F \mapsto F \circ t_m$ (`2 ≤ m`). -/
noncomputable def wienerLinearIsometryEquiv (m : ℕ) (hm : 2 ≤ m) :
    WienerSpaceIcc ≃ₗᵢ[ℝ] WienerSpaceShift m hm :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun F ↦ ⟨F.1.comp ⟨baseExpand m hm, continuous_baseExpand m hm⟩, by
        have : NeZero m := ⟨by omega⟩
        rw [mem_wienerSubmoduleShift_iff]
        exact ⟨by
            change F.1 (baseExpand m hm (constZero m)) = 0
            rw [baseExpand_constZero m hm]; exact F.2,
          fun x y hxy ↦ by change F.1 (baseExpand m hm x) = F.1 (baseExpand m hm y); rw [hxy]⟩⟩
      invFun := fun f ↦ ⟨wienerLiftCont m hm f, by
        have : NeZero m := ⟨by omega⟩
        change f.1 (upperLift m hm 0) = 0; rw [upperLift_zero m hm]
        exact (mem_wienerSubmoduleShift_iff.mp f.2).1⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl
      left_inv := fun F ↦ by
        ext s; change F.1 (baseExpand m hm (upperLift m hm s)) = F.1 s; rw [baseExpand_upperLift]
      right_inv := fun f ↦ by
        have : NeZero m := ⟨by omega⟩
        ext x; change f.1 (upperLift m hm (baseExpand m hm x)) = f.1 x
        exact (mem_wienerSubmoduleShift_iff.mp f.2).2 _ _ (baseExpand_upperLift m hm _) }
    (fun F ↦ by change ‖F.1.comp ⟨baseExpand m hm, continuous_baseExpand m hm⟩‖ ≤ ‖F.1‖
                rw [ContinuousMap.norm_le _ (norm_nonneg F.1)]; intro x
                exact F.1.norm_coe_le_norm (baseExpand m hm x))
    (fun f ↦ by change ‖wienerLiftCont m hm f‖ ≤ ‖f.1‖
                rw [ContinuousMap.norm_le _ (norm_nonneg f.1)]; intro s
                exact f.1.norm_coe_le_norm (upperLift m hm s))

@[simp, grind =] lemma wienerLinearIsometryEquiv_apply (m : ℕ) (hm : 2 ≤ m) (F : WienerSpaceIcc)
    (x : ShiftSpace m) : (wienerLinearIsometryEquiv m hm F).1 x = F.1 (baseExpand m hm x) := rfl

@[simp, grind =] lemma wienerLinearIsometryEquiv_symm_apply (m : ℕ) (hm : 2 ≤ m)
    (f : WienerSpaceShift m hm) (s : unitInterval) :
    ((wienerLinearIsometryEquiv m hm).symm f).1 s = f.1 (upperLift m hm s) := rfl

/-- Binary specialization of the Wiener space isometry
$W[0, 1] \simeq_{\mathbb{R}} W(\Omega_2)$. -/
noncomputable def binaryWienerLinearIsometryEquiv :
    WienerSpaceIcc ≃ₗᵢ[ℝ] WienerSpaceShift 2 (by norm_num) :=
  wienerLinearIsometryEquiv 2 (by norm_num)

end WienerSpaces

end Papers.arxiv_1603_00857
