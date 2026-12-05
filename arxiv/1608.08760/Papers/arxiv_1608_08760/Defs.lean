module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions, Energy Functional, and Interpolation Properties (`arXiv:1608.08760v2`, §1)

Formalization of the functional-analytic setting, solution spaces, damping and potential
hypotheses, energy functional, and interpolation conditions from Section 1 of Balti and May
(`arXiv:1608.08760v2`).

## Main declarations

- Local Sobolev space on `[0, ∞)` and energy solution class:
  `IsLocallyW11On`, `isLocallyW11On_def`, `isLocallyW11On_iff`,
  `IsLocallyW11On.completeSpace`, `IsLocallyW11On.continuousOn`,
  `IsLocallyW11On.hasWeakLineDerivOn`, `IsLocallyW11On.integrableOn`,
  `IsLocallyW11On.congr_on_Ici`, `IsLocallyW11On.of_integral_eq_sub`,
  `IsLocallyW11On.intervalIntegrable`,
  `IsLocallyW11On.integral_eq_sub`, `IsLocallyW11On.absolutelyContinuousOnInterval`,
  `IsLocallyW11On.ae_hasDerivAt`, `IsLocallyW11On.ae_deriv_eq`, `IsLocallyW11On.comp_clm`,
  `IsLocallyW11On.add`, `IsLocallyW11On.sub`, `IsLocallyW11On.neg`,
  `IsLocallyW11On.const_smul`, `isLocallyW11On_const`,
  `solVelH`, `solVelH_def`, `solVelH_apply`,
  `IsEnergySolutionClass`, `isEnergySolutionClass_def`, `isEnergySolutionClass_iff`,
  `IsEnergySolutionClass.completeSpace_V`, `IsEnergySolutionClass.completeSpace_H`,
  `hasDerivWithinAt_of_isLocallyW11On_ae_eq`, `eq_solVelH_of_isLocallyW11On_ae_eq`,
  `isEnergySolutionClass_iff_exists_continuous_vel`,
  `IsEnergySolutionClass.hasDerivWithinAt_solVelH`, `IsEnergySolutionClass.hasDerivAt_solVelH`,
  `IsEnergySolutionClass.eq_solVelH_of_continuousOn`.
- Damping, semi-coercive operator, convex potential, equation `(E_α)`, and energy:
  `IsDamping`, `isDamping_def`, `isDamping_iff`, `IsDamping.alpha_nonneg`,
  `IsDamping.alpha_lt_one`, `IsDamping.K_pos`, `IsDamping.t0_nonneg`, `IsDamping.w11`,
  `IsDamping.nonneg`, `IsDamping.lower_bound`, `IsDamping.ae_deriv_nonpos`,
  `IsDamping.pos_of_ge`, `IsDamping.ae_deriv_formula`,
  `IsDamping.antitoneOn`, `IsDamping.isLocallyW11On_rpow_mul`,
  `IsSemiCoercive`, `isSemiCoercive_def`, `isSemiCoercive_iff`, `IsSemiCoercive.symm`,
  `IsSemiCoercive.nonneg`, `IsSemiCoercive.exists_coercive_const`,
  `IsConvexPotential`, `isConvexPotential_def`, `isConvexPotential_iff`,
  `IsConvexPotential.continuous`, `IsConvexPotential.contDiff`, `IsConvexPotential.convexOn`,
  `IsConvexPotential.fderiv_eq`, `IsConvexPotential.hasFDerivAt`,
  `potential`, `potential_def`, `potential_apply`,
  `argMinSet`, `argMinSet_def`, `mem_argMinSet_iff`, `mem_argMinSet_iff_forall_le`,
  `minEnergy`, `minEnergy_def`,
  `IsDampedHyperbolicSol`, `isDampedHyperbolicSol_def`, `isDampedHyperbolicSol_iff`,
  `IsDampedHyperbolicSol.energySolutionClass`, `IsDampedHyperbolicSol.ae_eq`,
  `energyFn`, `energyFn_def`, `energyFn_apply`.
- Properties of the potential, equilibria, and energy:
  `potential_contDiff`, `potential_convexOn`, `hasFDerivAt_potential`, `fderiv_potential_eq`,
  `potential_sub_potential_ge_fderiv`, `fderiv_potential_mono`,
  `argMinSet_potential_eq_stationary`, `energyStar_eq_of_mem_argMinSet`,
  `energyStar_le_potential`, `energyFn_nonneg`, `energyFn_continuousOn`,
  `IsEnergySolutionClass.continuousOn_energyFn`.
- Interpolation properties (`HasInterpolationP`, `HasHolderInterpolation`):
  `HasInterpolationP`, `hasInterpolationP_def`, `hasInterpolationP_iff`,
  `HasHolderInterpolation`, `hasHolderInterpolation_def`, `hasHolderInterpolation_iff`,
  `hasInterpolationP_iff_seq`, `HasHolderInterpolation.toHasInterpolationP`.

## Source correspondence

- `main.tex` (§1, lines 63–203; §2, Lemma 2.3):
  - Class `(J)` (`\label{J}`, lines 128–132): `IsLocallyW11On`, `solVelH`,
    `IsEnergySolutionClass`, `isEnergySolutionClass_iff_exists_continuous_vel`.
  - Damping assumptions (`\label{h1}`, `\label{h2}`, lines 78–91): `IsDamping`,
    `IsDamping.ae_deriv_formula`, `IsDamping.antitoneOn`.
  - Semi-coercivity, convex potential (`\label{ppr}`), energy functional (`\label{Mn}`), and
    equation `(E_α)` (lines 92–169): `IsSemiCoercive`, `IsConvexPotential`, `potential`,
    `argMinSet`, `minEnergy`, `IsDampedHyperbolicSol`, `energyFn`, `potential_contDiff`,
    `potential_convexOn`, `fderiv_potential_eq`, `argMinSet_potential_eq_stationary`,
    `fderiv_potential_mono`, `potential_sub_potential_ge_fderiv`,
    `energyStar_eq_of_mem_argMinSet`, `energyStar_le_potential`, `energyFn_nonneg`,
    `energyFn_continuousOn`.
  - Standalone Gelfand-triple interpolation interfaces (paired with Lemma 2.3 `\label{Chill}`,
    lines 606–618): `HasInterpolationP`, `HasHolderInterpolation`,
    `hasInterpolationP_iff_seq`, `HasHolderInterpolation.toHasInterpolationP`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

/-! ### 1. Local `W^{1,1}` Spaces on `[0, ∞)` and the Energy Solution Class -/

section LocallyW11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : ℝ → E` with derivative `f' : ℝ → E` belongs to `W^{1,1}_{loc}([0, ∞); E)`
if `f` is continuous on `[0, ∞)`, and on every bounded interval `(0, T)` (`T > 0`), `f'` is the
weak line derivative of `f` and is Lebesgue integrable. -/
def IsLocallyW11On (f f' : ℝ → E) : Prop :=
  ContinuousOn f (Ici 0) ∧
    ∀ T > 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1 ∧
      IntegrableOn f' (Ioo 0 T)

/-- Definitional unfolding of `IsLocallyW11On`. -/
theorem isLocallyW11On_def (f f' : ℝ → E) :
    IsLocallyW11On f f' ↔ ContinuousOn f (Ici 0) ∧
      ∀ T > 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1 ∧
        IntegrableOn f' (Ioo 0 T) :=
  Iff.rfl

/-- Unfolding characterization of `IsLocallyW11On`. -/
@[simp, grind =]
theorem isLocallyW11On_iff {f f' : ℝ → E} :
    IsLocallyW11On f f' ↔ ContinuousOn f (Ici 0) ∧
      ∀ T > 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1 ∧
        IntegrableOn f' (Ioo 0 T) :=
  Iff.rfl

/-- A function in `W^{1,1}_{loc}([0, ∞); E)` takes values in a complete Banach space `E`. -/
theorem IsLocallyW11On.completeSpace {f f' : ℝ → E} (hf : IsLocallyW11On f f') :
    CompleteSpace E :=
  (hf.2 1 one_pos).1.completeSpace

/-- A function in `W^{1,1}_{loc}([0, ∞); E)` is continuous on `[0, ∞)`. -/
theorem IsLocallyW11On.continuousOn {f f' : ℝ → E} (hf : IsLocallyW11On f f') :
    ContinuousOn f (Ici 0) :=
  hf.1

/-- On every `(0, T)` with `T > 0`, `f'` is the weak line derivative of `f`. -/
theorem IsLocallyW11On.hasWeakLineDerivOn {f f' : ℝ → E} (hf : IsLocallyW11On f f')
    {T : ℝ} (hT : 0 < T) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1 :=
  (hf.2 T hT).1

/-- On every `(0, T)` with `T > 0`, `f'` is integrable on `(0, T)`. -/
theorem IsLocallyW11On.integrableOn {f f' : ℝ → E} (hf : IsLocallyW11On f f')
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn f' (Ioo 0 T) :=
  (hf.2 T hT).2

/-- Modifying a function outside `[0, ∞)` preserves `IsLocallyW11On`. -/
theorem IsLocallyW11On.congr_on_Ici {f g f' : ℝ → E} (hf : IsLocallyW11On f f')
    (heq : EqOn g f (Ici 0)) : IsLocallyW11On g f' := by
  refine ⟨hf.continuousOn.congr heq, fun T hT ↦ ⟨?_, hf.integrableOn hT⟩⟩
  refine (hf.hasWeakLineDerivOn hT).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (heq (Ioo_subset_Icc_self.trans Icc_subset_Ici_self <| ht)).symm

/-- Constructing `IsLocallyW11On f f'` from continuity on `[0, ∞)`, local integrability of `f'`,
and the fundamental theorem identity `f t - f 0 = ∫ r in 0..t, f' r` on `(0, ∞)`. -/
theorem IsLocallyW11On.of_integral_eq_sub [CompleteSpace E] {f f' : ℝ → E}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_int : ∀ T > 0, IntegrableOn f' (Ioo 0 T))
    (hftc : ∀ t > 0, f t - f 0 = ∫ r in (0 : ℝ)..t, f' r) : IsLocallyW11On f f' := by
  refine ⟨hf_cont, fun T hT ↦ ⟨?_, hf'_int T hT⟩⟩
  have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
    (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := (1 : ℝ)) (f 0)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hf'_int T hT))
  refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add f'))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Pi.add_apply, ← hftc t ht.1, add_sub_cancel]

/-- The weak derivative `f'` of `f ∈ W^{1,1}_{loc}([0, ∞); E)` is interval integrable on `[a, b]`
for all `a, b ≥ 0`. -/
theorem IsLocallyW11On.intervalIntegrable {f f' : ℝ → E} (hf : IsLocallyW11On f f')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f' volume a b := by
  have hT : 0 < max a b + 1 := by positivity
  have hintIcc : IntegrableOn f' (Icc 0 (max a b + 1)) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr (hf.integrableOn hT)
  have hsub : uIcc a b ⊆ Icc 0 (max a b + 1) := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨hta, htb⟩ | ⟨htb, hta⟩
    · exact ⟨ha.trans hta, htb.trans (by linarith [le_max_right a b])⟩
    · exact ⟨hb.trans htb, hta.trans (by linarith [le_max_left a b])⟩
  exact intervalIntegrable_iff.mpr (hintIcc.mono_set (uIoc_subset_uIcc.trans hsub))

/-- Fundamental theorem of calculus for `W^{1,1}_{loc}([0, ∞); E)`: for all `a, b ≥ 0`,
`∫ r in a..b, f' r = f b - f a`. -/
theorem IsLocallyW11On.integral_eq_sub {f f' : ℝ → E} (hf : IsLocallyW11On f f')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∫ r in a..b, f' r = f b - f a := by
  let T : ℝ := max a b + 1
  have hT : 0 < T := by positivity
  have ha_mem : a ∈ Icc 0 T := ⟨ha, by linarith [le_max_left a b]⟩
  have hb_mem : b ∈ Icc 0 T := ⟨hb, by linarith [le_max_right a b]⟩
  exact (hf.hasWeakLineDerivOn hT).integral_eq_sub (hf.integrableOn hT)
    (hf.continuousOn.mono Icc_subset_Ici_self) EventuallyEq.rfl ha_mem hb_mem

/-- Every `f ∈ W^{1,1}_{loc}([0, ∞); E)` is absolutely continuous on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem IsLocallyW11On.absolutelyContinuousOnInterval {f f' : ℝ → E} (hf : IsLocallyW11On f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval f a b := by
  let T : ℝ := b + 1
  have hT : 0 < T := by linarith
  have hAC : AbsolutelyContinuousOnInterval f 0 T :=
    (hf.hasWeakLineDerivOn hT).absolutelyContinuousOnInterval (hf.integrableOn hT)
      (hf.continuousOn.mono Icc_subset_Ici_self) EventuallyEq.rfl hT.le
  refine hAC.mono ?_
  rw [uIcc_of_le hab, uIcc_of_le hT.le]
  exact Icc_subset_Icc ha (by linarith)

/-- Every `f ∈ W^{1,1}_{loc}([0, ∞); E)` is classically differentiable almost everywhere on
`(0, ∞)` with derivative `f'`. -/
theorem IsLocallyW11On.ae_hasDerivAt {f f' : ℝ → E} (hf : IsLocallyW11On f f') :
    ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt f (f' t) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioc (0 : ℝ) (n + 1 : ℝ) → HasDerivAt f (f' t) t := fun n ↦ by
    have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := (hf.hasWeakLineDerivOn hT).ae_hasDerivAt
      (hf.continuousOn.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
      EventuallyEq.rfl hT.le
    simpa only [uIoc_of_le hT.le] using h
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hn] with t ht ht_pos
  obtain ⟨n, hn_gt⟩ := exists_nat_gt t
  exact ht n ⟨ht_pos, by linarith⟩

/-- The classical derivative of `f ∈ W^{1,1}_{loc}([0, ∞); E)` agrees almost everywhere on `(0, ∞)`
with its weak derivative `f'`. -/
theorem IsLocallyW11On.ae_deriv_eq {f f' : ℝ → E} (hf : IsLocallyW11On f f') :
    deriv f =ᵐ[volume.restrict (Ioi 0)] f' :=
  hf.ae_hasDerivAt.mono fun _ ht ↦ ht.deriv

/-- Composition of a `W^{1,1}_{loc}([0, ∞); E)` function with a continuous linear map
`L : E →L[ℝ] F` into a Banach space `F` belongs to `W^{1,1}_{loc}([0, ∞); F)`. -/
theorem IsLocallyW11On.comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f f' : ℝ → E} (hf : IsLocallyW11On f f') (L : E →L[ℝ] F) :
    IsLocallyW11On (fun t ↦ L (f t)) (fun t ↦ L (f' t)) := by
  have := hf.completeSpace
  refine ⟨L.continuous.comp_continuousOn hf.continuousOn, fun T hT ↦ ?_⟩
  exact ⟨(hf.hasWeakLineDerivOn hT).clm_comp L, L.integrable_comp (hf.integrableOn hT)⟩

/-- Constant functions belong to `W^{1,1}_{loc}([0, ∞); E)` with weak derivative `0`. -/
theorem isLocallyW11On_const [CompleteSpace E] (c : E) :
    IsLocallyW11On (fun _ : ℝ ↦ c) (fun _ : ℝ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨TauCeti.hasWeakLineDerivOn_const c, integrableOn_zero⟩⟩

/-- Sum of two functions in `W^{1,1}_{loc}([0, ∞); E)` lies in `W^{1,1}_{loc}([0, ∞); E)`. -/
theorem IsLocallyW11On.add {f f' g g' : ℝ → E} (hf : IsLocallyW11On f f')
    (hg : IsLocallyW11On g g') : IsLocallyW11On (f + g) (f' + g') :=
  ⟨hf.continuousOn.add hg.continuousOn, fun _ hT ↦
    ⟨(hf.hasWeakLineDerivOn hT).add (hg.hasWeakLineDerivOn hT),
      (hf.integrableOn hT).add (hg.integrableOn hT)⟩⟩

/-- Negation preserves `W^{1,1}_{loc}([0, ∞); E)`. -/
theorem IsLocallyW11On.neg {f f' : ℝ → E} (hf : IsLocallyW11On f f') :
    IsLocallyW11On (-f) (-f') :=
  ⟨hf.continuousOn.neg, fun _ hT ↦
    ⟨(hf.hasWeakLineDerivOn hT).neg, (hf.integrableOn hT).neg⟩⟩

/-- Difference of two functions in `W^{1,1}_{loc}([0, ∞); E)` lies in `W^{1,1}_{loc}([0, ∞); E)`. -/
theorem IsLocallyW11On.sub {f f' g g' : ℝ → E} (hf : IsLocallyW11On f f')
    (hg : IsLocallyW11On g g') : IsLocallyW11On (f - g) (f' - g') :=
  ⟨hf.continuousOn.sub hg.continuousOn, fun _ hT ↦
    ⟨(hf.hasWeakLineDerivOn hT).sub (hg.hasWeakLineDerivOn hT),
      (hf.integrableOn hT).sub (hg.integrableOn hT)⟩⟩

/-- Scalar multiplication by a constant preserves `W^{1,1}_{loc}([0, ∞); E)`. -/
theorem IsLocallyW11On.const_smul {f f' : ℝ → E} (hf : IsLocallyW11On f f') (c : ℝ) :
    IsLocallyW11On (c • f) (c • f') :=
  ⟨hf.continuousOn.const_smul c, fun _ hT ↦
    ⟨(hf.hasWeakLineDerivOn hT).const_smul c, (hf.integrableOn hT).smul c⟩⟩

end LocallyW11

section SolutionClass

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The canonical `H`-valued velocity of a trajectory `u : ℝ → V` pushed forward along
`ι : V →L[ℝ] H`, defined via the within-`[0, ∞)` derivative `derivWithin (ι ∘ u) (Ici 0)`. -/
def solVelH (ι : V →L[ℝ] H) (u : ℝ → V) : ℝ → H :=
  fun t ↦ derivWithin (fun s ↦ ι (u s)) (Ici 0) t

/-- Definitional unfolding of `solVelH`. -/
theorem solVelH_def (ι : V →L[ℝ] H) (u : ℝ → V) :
    solVelH ι u = fun t ↦ derivWithin (fun s ↦ ι (u s)) (Ici 0) t :=
  rfl

/-- Pointwise evaluation formula for `solVelH`. -/
@[simp, grind =]
theorem solVelH_apply (ι : V →L[ℝ] H) (u : ℝ → V) (t : ℝ) :
    solVelH ι u t = derivWithin (fun s ↦ ι (u s)) (Ici 0) t :=
  rfl

/-- Membership of `u` in the energy solution class
`W^{2,1}_{loc}(\mathbb{R}^+, H) ∩ W^{1,1}_{loc}(\mathbb{R}^+, V)` with `V`-valued weak
derivative `u'` and `H`-valued weak second derivative `u''`. -/
def IsEnergySolutionClass (ι : V →L[ℝ] H) (u u' : ℝ → V) (u'' : ℝ → H) : Prop :=
  IsLocallyW11On u u' ∧ IsLocallyW11On (solVelH ι u) u'' ∧
    (solVelH ι u =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t))

/-- Definitional unfolding of `IsEnergySolutionClass`. -/
theorem isEnergySolutionClass_def (ι : V →L[ℝ] H) (u u' : ℝ → V) (u'' : ℝ → H) :
    IsEnergySolutionClass ι u u' u'' ↔ IsLocallyW11On u u' ∧ IsLocallyW11On (solVelH ι u) u'' ∧
      (solVelH ι u =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t)) :=
  Iff.rfl

/-- Unfolding characterization of `IsEnergySolutionClass`. -/
@[simp, grind =]
theorem isEnergySolutionClass_iff {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H} :
    IsEnergySolutionClass ι u u' u'' ↔ IsLocallyW11On u u' ∧ IsLocallyW11On (solVelH ι u) u'' ∧
      (solVelH ι u =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t)) :=
  Iff.rfl

/-- An energy-class solution has complete domain space `V`. -/
theorem IsEnergySolutionClass.completeSpace_V {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsEnergySolutionClass ι u u' u'') : CompleteSpace V :=
  h.1.completeSpace

/-- An energy-class solution has complete pivot space `H`. -/
theorem IsEnergySolutionClass.completeSpace_H {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsEnergySolutionClass ι u u' u'') : CompleteSpace H :=
  h.2.1.completeSpace

/-- If `u ∈ W^{1,1}_{loc}([0, ∞); V)` and `v : ℝ → H` is continuous on `[0, ∞)` and agrees almost
everywhere on `(0, ∞)` with `ι ∘ u'`, then `t ↦ ι (u t)` has within-`[0, ∞)` derivative `v t`
at every `t ≥ 0`. -/
theorem hasDerivWithinAt_of_isLocallyW11On_ae_eq [CompleteSpace H]
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {v : ℝ → H}
    (hu : IsLocallyW11On u u') (hv : ContinuousOn v (Ici 0))
    (hvae : v =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ι (u s)) (v t) (Ici 0) t := by
  have hιu : IsLocallyW11On (fun s ↦ ι (u s)) (fun s ↦ ι (u' s)) := hu.comp_clm ι
  have heq : ∀ s ∈ Ici (0 : ℝ), ι (u s) = ι (u t) + ∫ r in t..s, v r := by
    intro s hs
    have hftc := hιu.integral_eq_sub ht hs
    have hsub : uIoc t s ⊆ Ioi 0 := by
      intro r hr
      rcases hr with ⟨hr1, _⟩
      exact lt_of_le_of_lt (le_min ht hs) hr1
    have hcongr : ∫ r in t..s, ι (u' r) = ∫ r in t..s, v r :=
      intervalIntegral.integral_congr_ae
        (((ae_restrict_iff' measurableSet_Ioi).1 hvae.symm).mono fun r hr hrm ↦ hr (hsub hrm))
    rw [hcongr] at hftc
    rw [hftc]
    abel
  have hint : IntervalIntegrable v volume t t := IntervalIntegrable.refl
  have hderiv_prim : HasDerivWithinAt (fun s ↦ ι (u t) + ∫ r in t..s, v r) (v t) (Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hcont_r : ContinuousWithinAt v (Ioi 0) 0 :=
        (hv 0 self_mem_Ici).mono Ioi_subset_Ici_self
      have hmeas_r : StronglyMeasurableAtFilter v (𝓝[Ioi 0] 0) :=
        (hv.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
      have hprim := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0)
        hint hmeas_r hcont_r
      exact hprim.const_add (ι (u 0))
    · have hcont_t : ContinuousAt v t := hv.continuousAt (Ici_mem_nhds ht_pos)
      have hmeas_t : StronglyMeasurableAtFilter v (𝓝 t) :=
        (hv.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
      have hprim := intervalIntegral.integral_hasDerivAt_right hint hmeas_t hcont_t
      exact (hprim.const_add (ι (u t))).hasDerivWithinAt
  exact hderiv_prim.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ heq s hs)
    (heq t ht)

/-- Under the hypotheses of `hasDerivWithinAt_of_isLocallyW11On_ae_eq`, `v t = solVelH ι u t`
at every `t ≥ 0`. -/
theorem eq_solVelH_of_isLocallyW11On_ae_eq [CompleteSpace H]
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {v : ℝ → H}
    (hu : IsLocallyW11On u u') (hv : ContinuousOn v (Ici 0))
    (hvae : v =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t))
    {t : ℝ} (ht : 0 ≤ t) :
    v t = solVelH ι u t :=
  ((hasDerivWithinAt_of_isLocallyW11On_ae_eq hu hv hvae ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)).symm

/-- Existence of a continuous `W^{1,1}_{loc}([0, ∞); H)` velocity representative agreeing a.e.
with `ι ∘ u'` on `(0, ∞)` characterizes `IsEnergySolutionClass`. -/
theorem isEnergySolutionClass_iff_exists_continuous_vel
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H} :
    IsEnergySolutionClass ι u u' u'' ↔
      IsLocallyW11On u u' ∧ ∃ v : ℝ → H, IsLocallyW11On v u'' ∧
        (v =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t)) := by
  constructor
  · intro h
    exact ⟨h.1, solVelH ι u, h.2.1, h.2.2⟩
  · rintro ⟨hu, v, hv, hvae⟩
    have := hv.completeSpace
    have heq : EqOn (solVelH ι u) v (Ici 0) := fun t ht ↦
      (eq_solVelH_of_isLocallyW11On_ae_eq hu hv.continuousOn hvae ht).symm
    refine ⟨hu, hv.congr_on_Ici heq, ?_⟩
    filter_upwards [hvae, ae_restrict_mem measurableSet_Ioi] with t ht htp
    rw [heq (Ioi_subset_Ici_self htp)]
    exact ht

/-- For an energy-class solution, `ι ∘ u` is differentiable within `[0, ∞)` at every `t ≥ 0`
with derivative `solVelH ι u t`. -/
theorem IsEnergySolutionClass.hasDerivWithinAt_solVelH
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsEnergySolutionClass ι u u' u'') {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ι (u s)) (solVelH ι u t) (Ici 0) t := by
  have := h.completeSpace_H
  exact hasDerivWithinAt_of_isLocallyW11On_ae_eq h.1 h.2.1.continuousOn h.2.2 ht

/-- For an energy-class solution, `ι ∘ u` is classically differentiable at every `t > 0`
with derivative `solVelH ι u t`. -/
theorem IsEnergySolutionClass.hasDerivAt_solVelH
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsEnergySolutionClass ι u u' u'') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ι (u s)) (solVelH ι u t) t :=
  (h.hasDerivWithinAt_solVelH ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Any continuous function on `[0, ∞)` agreeing with `ι ∘ u'` a.e. on `(0, ∞)` coincides with
`solVelH ι u` everywhere on `[0, ∞)`. -/
theorem IsEnergySolutionClass.eq_solVelH_of_continuousOn
    {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsEnergySolutionClass ι u u' u'') {v : ℝ → H}
    (hv : ContinuousOn v (Ici 0))
    (hvae : v =ᵐ[volume.restrict (Ioi 0)] fun t ↦ ι (u' t))
    {t : ℝ} (ht : 0 ≤ t) : v t = solVelH ι u t := by
  have := h.completeSpace_H
  exact eq_solVelH_of_isLocallyW11On_ae_eq h.1 hv hvae ht

end SolutionClass

/-! ### 2. Damping Coefficient, Semi-Coercive Operator, Convex Potential, and Equation `(E_α)` -/

section Damping

/-- Damping coefficient assumptions on `[0, ∞)`: `0 ≤ α < 1`, `K > 0`, `t₀ ≥ 0`,
`γ ∈ W^{1,1}_{loc}([0, ∞); ℝ)`, `γ ≥ 0` on `[0, ∞)`, `γ(t) ≥ K / (1 + t)^α` for `t ≥ t₀`, and
`((1 + t)^α γ(t))' ≤ 0` almost everywhere on `(t₀, ∞)`. -/
def IsDamping (γ γ' : ℝ → ℝ) (K t₀ α : ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ 0 < K ∧ 0 ≤ t₀ ∧ IsLocallyW11On γ γ' ∧
    (∀ t ≥ 0, 0 ≤ γ t) ∧ (∀ t ≥ t₀, K / (1 + t) ^ α ≤ γ t) ∧
    (∀ᵐ t ∂volume.restrict (Ioi t₀), deriv (fun s ↦ (1 + s) ^ α * γ s) t ≤ 0)

/-- Definitional unfolding of `IsDamping`. -/
theorem isDamping_def (γ γ' : ℝ → ℝ) (K t₀ α : ℝ) :
    IsDamping γ γ' K t₀ α ↔
      0 ≤ α ∧ α < 1 ∧ 0 < K ∧ 0 ≤ t₀ ∧ IsLocallyW11On γ γ' ∧
        (∀ t ≥ 0, 0 ≤ γ t) ∧ (∀ t ≥ t₀, K / (1 + t) ^ α ≤ γ t) ∧
        (∀ᵐ t ∂volume.restrict (Ioi t₀), deriv (fun s ↦ (1 + s) ^ α * γ s) t ≤ 0) :=
  Iff.rfl

/-- Unfolding characterization of `IsDamping`. -/
@[simp, grind =]
theorem isDamping_iff {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} :
    IsDamping γ γ' K t₀ α ↔
      0 ≤ α ∧ α < 1 ∧ 0 < K ∧ 0 ≤ t₀ ∧ IsLocallyW11On γ γ' ∧
        (∀ t ≥ 0, 0 ≤ γ t) ∧ (∀ t ≥ t₀, K / (1 + t) ^ α ≤ γ t) ∧
        (∀ᵐ t ∂volume.restrict (Ioi t₀), deriv (fun s ↦ (1 + s) ^ α * γ s) t ≤ 0) :=
  Iff.rfl

/-- Under `IsDamping`, `0 ≤ α`. -/
theorem IsDamping.alpha_nonneg {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    0 ≤ α :=
  hγ.1

/-- Under `IsDamping`, `α < 1`. -/
theorem IsDamping.alpha_lt_one {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    α < 1 :=
  hγ.2.1

/-- Under `IsDamping`, `0 < K`. -/
theorem IsDamping.K_pos {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    0 < K :=
  hγ.2.2.1

/-- Under `IsDamping`, `0 ≤ t₀`. -/
theorem IsDamping.t0_nonneg {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    0 ≤ t₀ :=
  hγ.2.2.2.1

/-- Under `IsDamping`, `γ ∈ W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative `γ'`. -/
theorem IsDamping.w11 {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    IsLocallyW11On γ γ' :=
  hγ.2.2.2.2.1

/-- Under `IsDamping`, `0 ≤ γ t` for all `t ≥ 0`. -/
theorem IsDamping.nonneg {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ γ t :=
  hγ.2.2.2.2.2.1 t ht

/-- Under `IsDamping`, `K / (1 + t)^α ≤ γ t` for all `t ≥ t₀`. -/
theorem IsDamping.lower_bound {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α)
    {t : ℝ} (ht : t₀ ≤ t) : K / (1 + t) ^ α ≤ γ t :=
  hγ.2.2.2.2.2.2.1 t ht

/-- Under `IsDamping`, `((1 + t)^α γ(t))' ≤ 0` almost everywhere on `(t₀, ∞)`. -/
theorem IsDamping.ae_deriv_nonpos {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀), deriv (fun s ↦ (1 + s) ^ α * γ s) t ≤ 0 :=
  hγ.2.2.2.2.2.2.2

/-- Under `IsDamping`, `γ` is strictly positive on `[t₀, ∞)`. -/
theorem IsDamping.pos_of_ge {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α)
    {t : ℝ} (ht : t₀ ≤ t) : 0 < γ t := by
  have ht0 : 0 ≤ t₀ := hγ.t0_nonneg
  have h1 : 0 < 1 + t := by linarith
  have hrpow : 0 < (1 + t) ^ α := Real.rpow_pos_of_pos h1 α
  exact lt_of_lt_of_le (div_pos hγ.K_pos hrpow) (hγ.lower_bound ht)

/-- Product-rule formula for the weighted damping derivative almost everywhere on `(t₀, ∞)`:
`α (1 + t)^(α - 1) γ(t) + (1 + t)^α γ'(t) ≤ 0`. -/
theorem IsDamping.ae_deriv_formula {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t ≤ 0 := by
  have hγ_deriv : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt γ (γ' t) t :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hγ.t0_nonneg) hγ.w11.ae_hasDerivAt
  filter_upwards [hγ_deriv, hγ.ae_deriv_nonpos, ae_restrict_mem measurableSet_Ioi] with
      t ht_d ht_le ht_mem
  have ht_gt : t₀ < t := ht_mem
  have ht0 : 0 ≤ t₀ := hγ.t0_nonneg
  have hpos : 0 < 1 + t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ α) (α * (1 + t) ^ (α - 1)) t := by
    simpa only [one_mul] using hlin.rpow_const (Or.inl hpos.ne')
  have hprod := hrpow.mul ht_d
  change HasDerivAt (fun s : ℝ ↦ (1 + s) ^ α * γ s)
    (α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) t at hprod
  rwa [hprod.deriv] at ht_le

private lemma rpow_mul_sub_eq_integral {γ γ' : ℝ → ℝ} (hγ : IsLocallyW11On γ γ')
    (α : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + b) ^ α * γ b - (1 + a) ^ α * γ a =
      ∫ t in a..b, (α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) := by
  let f : ℝ → ℝ := fun s ↦ (1 + s) ^ α
  let f' : ℝ → ℝ := fun s ↦ α * (1 + s) ^ (α - 1)
  have hf_cont : ContinuousOn f (uIcc a b) := by
    refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact Or.inl (by dsimp; linarith [ha, hs.1])
  have hf'_cont : ContinuousOn f' (uIcc a b) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.add continuous_id).continuousOn ?_)
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact Or.inl (by dsimp; linarith [ha, hs.1])
  have hf_ac : AbsolutelyContinuousOnInterval f a b := by
    refine hf_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      ?_ hf'_cont.intervalIntegrable
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    have hpos : 0 < 1 + t := by linarith [ha, ht.1.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    simpa only [one_mul] using hlin.rpow_const (Or.inl hpos.ne')
  have hg_ac : AbsolutelyContinuousOnInterval γ a b := hγ.absolutelyContinuousOnInterval ha hab
  have hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t := by
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    have hpos : 0 < 1 + t := by linarith [ha, ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    simpa only [one_mul] using hlin.rpow_const (Or.inl hpos.ne')
  have hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hγ.ae_hasDerivAt] with t ht hmem
    rw [uIoc_of_le hab] at hmem
    exact ht (lt_of_le_of_lt ha hmem.1)
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hff' hgg'
  have hγ_sub : uIcc a b ⊆ Ici 0 := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
  have hint1 : IntervalIntegrable (fun t ↦ f' t * γ t) volume a b :=
    (hf'_cont.mul (hγ.continuousOn.mono hγ_sub)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ f t * γ' t) volume a b :=
    (hγ.intervalIntegrable ha (ha.trans hab)).continuousOn_mul hf_cont
  rw [intervalIntegral.integral_add hint1 hint2]
  linarith

/-- The weighted damping function `t ↦ (1 + t)^α * γ(t)` is nonincreasing on `[t₀, ∞)`. -/
theorem IsDamping.antitoneOn {γ γ' : ℝ → ℝ} {K t₀ α : ℝ} (hγ : IsDamping γ γ' K t₀ α) :
    AntitoneOn (fun t ↦ (1 + t) ^ α * γ t) (Ici t₀) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := hγ.2.2.2.1.trans ha
  have hsub_eq := rpow_mul_sub_eq_integral hγ.2.2.2.2.1 α ha0 hab
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a b),
      α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t ≤ 0 := by
    have hsubIoi : Ioc a b ⊆ Ioi t₀ := fun t ht ↦ lt_of_le_of_lt ha ht.1
    exact ae_restrict_of_ae_restrict_of_subset hsubIoi hγ.ae_deriv_formula
  have hint_nonpos : ∫ t in a..b, (α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonpos_of_ae hae
  linarith

/-- The weighted damping function `t ↦ (1 + t)^α * γ(t)` belongs to `W^{1,1}_{loc}([0, ∞); ℝ)`
with derivative `t ↦ α (1 + t)^(α - 1) γ(t) + (1 + t)^α γ'(t)`. -/
theorem IsDamping.isLocallyW11On_rpow_mul {γ γ' : ℝ → ℝ} {K t₀ α : ℝ}
    (hγ : IsDamping γ γ' K t₀ α) :
    IsLocallyW11On (fun t ↦ (1 + t) ^ α * γ t)
      (fun t ↦ α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) := by
  have hw_cont : ContinuousOn (fun t ↦ (1 + t) ^ α * γ t) (Ici 0) := by
    refine (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_).mul
      hγ.w11.continuousOn
    intro t ht
    exact Or.inl (by dsimp; linarith [mem_Ici.mp ht])
  refine IsLocallyW11On.of_integral_eq_sub hw_cont (fun T hT ↦ ?_) (fun t ht ↦ ?_)
  · have hf_cont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ α) (Icc 0 T) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro s hs
      exact Or.inl (by dsimp; linarith [hs.1])
    have hf'_cont : ContinuousOn (fun s : ℝ ↦ α * (1 + s) ^ (α - 1)) (Icc 0 T) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_const.add continuous_id).continuousOn ?_)
      intro s hs
      exact Or.inl (by dsimp; linarith [hs.1])
    have hint1 : IntegrableOn (fun s ↦ α * (1 + s) ^ (α - 1) * γ s) (Ioo 0 T) :=
      ((hf'_cont.mul (hγ.w11.continuousOn.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun s ↦ (1 + s) ^ α * γ' s) (Ioo 0 T) := by
      have hi : IntervalIntegrable (fun s ↦ (1 + s) ^ α * γ' s) volume 0 T :=
        (hγ.w11.intervalIntegrable le_rfl hT.le).continuousOn_mul (uIcc_of_le hT.le ▸ hf_cont)
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hi
    exact hint1.add hint2
  · exact rpow_mul_sub_eq_integral hγ.w11 α le_rfl ht.le

end Damping

section OperatorAndPotential

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Semi-coercivity of a continuous linear operator `A : V →L[ℝ] V*` relative to `ι : V →L[ℝ] H`:
the associated bilinear form is symmetric, positive semidefinite, and satisfies Gårding's
inequality `μ ‖v‖^2 ≤ A v v + λ ‖ι v‖^2` for some `λ ≥ 0` and `μ > 0`. -/
def IsSemiCoercive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) : Prop :=
  (∀ v w : V, A v w = A w v) ∧ (∀ v : V, 0 ≤ A v v) ∧
    ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 < mu ∧ ∀ v : V, mu * ‖v‖ ^ 2 ≤ A v v + lam * ‖ι v‖ ^ 2

/-- Definitional unfolding of `IsSemiCoercive`. -/
theorem isSemiCoercive_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) :
    IsSemiCoercive ι A ↔ (∀ v w : V, A v w = A w v) ∧ (∀ v : V, 0 ≤ A v v) ∧
      ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 < mu ∧ ∀ v : V, mu * ‖v‖ ^ 2 ≤ A v v + lam * ‖ι v‖ ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `IsSemiCoercive`. -/
@[simp, grind =]
theorem isSemiCoercive_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} :
    IsSemiCoercive ι A ↔ (∀ v w : V, A v w = A w v) ∧ (∀ v : V, 0 ≤ A v v) ∧
      ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 < mu ∧ ∀ v : V, mu * ‖v‖ ^ 2 ≤ A v v + lam * ‖ι v‖ ^ 2 :=
  Iff.rfl

/-- Symmetry of the bilinear form associated to a semi-coercive operator. -/
theorem IsSemiCoercive.symm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} (hA : IsSemiCoercive ι A)
    (v w : V) : A v w = A w v :=
  hA.1 v w

/-- Nonnegativity of the quadratic form associated to a semi-coercive operator. -/
theorem IsSemiCoercive.nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} (hA : IsSemiCoercive ι A)
    (v : V) : 0 ≤ A v v :=
  hA.2.1 v

/-- Gårding semi-coercivity constants from `IsSemiCoercive`. -/
theorem IsSemiCoercive.exists_coercive_const {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} (hA : IsSemiCoercive ι A) :
    ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 < mu ∧ ∀ v : V, mu * ‖v‖ ^ 2 ≤ A v v + lam * ‖ι v‖ ^ 2 :=
  hA.2.2

/-- `f : V → V*` derives from a `C¹` convex potential `F : V → ℝ` when `f` is continuous, `F` is
`C¹` and convex on `V`, and `F'(u)(v) = f(u)(v)` for all `u, v ∈ V`. -/
def IsConvexPotential (f : V → StrongDual ℝ V) (F : V → ℝ) : Prop :=
  Continuous f ∧ ContDiff ℝ 1 F ∧ ConvexOn ℝ univ F ∧ ∀ u v : V, fderiv ℝ F u v = f u v

/-- Definitional unfolding of `IsConvexPotential`. -/
theorem isConvexPotential_def (f : V → StrongDual ℝ V) (F : V → ℝ) :
    IsConvexPotential f F ↔
      Continuous f ∧ ContDiff ℝ 1 F ∧ ConvexOn ℝ univ F ∧ ∀ u v : V, fderiv ℝ F u v = f u v :=
  Iff.rfl

/-- Unfolding characterization of `IsConvexPotential`. -/
@[simp, grind =]
theorem isConvexPotential_iff {f : V → StrongDual ℝ V} {F : V → ℝ} :
    IsConvexPotential f F ↔
      Continuous f ∧ ContDiff ℝ 1 F ∧ ConvexOn ℝ univ F ∧ ∀ u v : V, fderiv ℝ F u v = f u v :=
  Iff.rfl

/-- Under `IsConvexPotential f F`, `f` is continuous. -/
theorem IsConvexPotential.continuous {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hF : IsConvexPotential f F) : Continuous f :=
  hF.1

/-- Under `IsConvexPotential f F`, `F` is `C¹`. -/
theorem IsConvexPotential.contDiff {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hF : IsConvexPotential f F) : ContDiff ℝ 1 F :=
  hF.2.1

/-- Under `IsConvexPotential f F`, `F` is convex on `V`. -/
theorem IsConvexPotential.convexOn {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hF : IsConvexPotential f F) : ConvexOn ℝ univ F :=
  hF.2.2.1

/-- Under `IsConvexPotential f F`, `fderiv ℝ F u = f u` for every `u ∈ V`. -/
theorem IsConvexPotential.fderiv_eq {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hF : IsConvexPotential f F) (u : V) : fderiv ℝ F u = f u :=
  ContinuousLinearMap.ext fun v ↦ hF.2.2.2 u v

/-- Under `IsConvexPotential f F`, `F` has Fréchet derivative `f u` at every `u ∈ V`. -/
theorem IsConvexPotential.hasFDerivAt {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hF : IsConvexPotential f F) (u : V) : HasFDerivAt F (f u) u :=
  hF.fderiv_eq u ▸ (hF.contDiff.differentiable one_ne_zero u).hasFDerivAt

/-- The total potential energy `Φ(v) = (1 / 2) A v v + F v` on `V`. -/
def potential (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * A v v + F v

/-- Definitional unfolding of `potential`. -/
theorem potential_def (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (v : V) :
    potential A F v = (1 / 2 : ℝ) * A v v + F v :=
  rfl

/-- Evaluation formula for `potential`. -/
@[simp, grind =]
theorem potential_apply (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (v : V) :
    potential A F v = (1 / 2 : ℝ) * A v v + F v :=
  rfl

/-- The set of global minimizers `\arg\min Φ` on `V`. -/
def argMinSet {W : Type*} (Φ : W → ℝ) : Set W :=
  {v : W | IsMinOn Φ univ v}

/-- Definitional unfolding of `argMinSet`. -/
theorem argMinSet_def {W : Type*} (Φ : W → ℝ) :
    argMinSet Φ = {v : W | IsMinOn Φ univ v} :=
  rfl

/-- Membership characterization for `argMinSet`. -/
@[simp, grind =]
theorem mem_argMinSet_iff {W : Type*} {Φ : W → ℝ} {v : W} :
    v ∈ argMinSet Φ ↔ IsMinOn Φ univ v :=
  Iff.rfl

/-- Pointwise characterization of membership in `argMinSet`. -/
theorem mem_argMinSet_iff_forall_le {W : Type*} {Φ : W → ℝ} {v : W} :
    v ∈ argMinSet Φ ↔ ∀ w : W, Φ v ≤ Φ w := by
  simp [isMinOn_univ_iff]

/-- The infimal energy `Φ^* = \inf_V Φ`. -/
def minEnergy {W : Type*} (Φ : W → ℝ) : ℝ :=
  sInf (Set.range Φ)

/-- Definitional unfolding of `minEnergy`. -/
theorem minEnergy_def {W : Type*} (Φ : W → ℝ) :
    minEnergy Φ = sInf (Set.range Φ) :=
  rfl

/-- A global solution `(u, u', u'')` to the damped semilinear hyperbolic equation `(E_α)` in
`W^{2,1}_{loc}(\mathbb{R}^+, H) ∩ W^{1,1}_{loc}(\mathbb{R}^+, V)`. -/
def IsDampedHyperbolicSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (γ : ℝ → ℝ) (A : V →L[ℝ] StrongDual ℝ V) (f : V → StrongDual ℝ V)
    (g : ℝ → H) (u u' : ℝ → V) (u'' : ℝ → H) : Prop :=
  IsEnergySolutionClass ι u u' u'' ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      ι.gelfandDual (u'' t + γ t • solVelH ι u t) + (A (u t) + f (u t)) = ι.gelfandDual (g t)

/-- Definitional unfolding of `IsDampedHyperbolicSol`. -/
theorem isDampedHyperbolicSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (γ : ℝ → ℝ) (A : V →L[ℝ] StrongDual ℝ V) (f : V → StrongDual ℝ V)
    (g : ℝ → H) (u u' : ℝ → V) (u'' : ℝ → H) :
    IsDampedHyperbolicSol ι γ A f g u u' u'' ↔
      IsEnergySolutionClass ι u u' u'' ∧
        ∀ᵐ t ∂volume.restrict (Ioi 0),
          ι.gelfandDual (u'' t + γ t • solVelH ι u t) + (A (u t) + f (u t)) =
            ι.gelfandDual (g t) :=
  Iff.rfl

/-- Unfolding characterization of `IsDampedHyperbolicSol`. -/
@[simp, grind =]
theorem isDampedHyperbolicSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {γ : ℝ → ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H} :
    IsDampedHyperbolicSol ι γ A f g u u' u'' ↔
      IsEnergySolutionClass ι u u' u'' ∧
        ∀ᵐ t ∂volume.restrict (Ioi 0),
          ι.gelfandDual (u'' t + γ t • solVelH ι u t) + (A (u t) + f (u t)) =
            ι.gelfandDual (g t) :=
  Iff.rfl

/-- A solution to `(E_α)` belongs to the energy solution class `(J)`. -/
theorem IsDampedHyperbolicSol.energySolutionClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {γ : ℝ → ℝ} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsDampedHyperbolicSol ι γ A f g u u' u'') : IsEnergySolutionClass ι u u' u'' :=
  h.1

/-- The differential equation `(E_α)` holds almost everywhere on `(0, ∞)` in `V*`. -/
theorem IsDampedHyperbolicSol.ae_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {γ : ℝ → ℝ} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (h : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      ι.gelfandDual (u'' t + γ t • solVelH ι u t) + (A (u t) + f (u t)) = ι.gelfandDual (g t) :=
  h.2

/-- The energy functional `\mathcal{E}(t) = \frac{1}{2} |u'(t)|^2 + Φ(u(t)) - Φ^*`. -/
def energyFn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (u : ℝ → V) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 + potential A F (u t) - minEnergy (potential A F)

/-- Definitional unfolding of `energyFn`. -/
theorem energyFn_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (u : ℝ → V) (t : ℝ) :
    energyFn ι A F u t =
      (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 + potential A F (u t) - minEnergy (potential A F) :=
  rfl

/-- Evaluation formula for `energyFn`. -/
@[simp, grind =]
theorem energyFn_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) (F : V → ℝ) (u : ℝ → V) (t : ℝ) :
    energyFn ι A F u t =
      (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 + potential A F (u t) - minEnergy (potential A F) :=
  rfl

end OperatorAndPotential

/-! ### 3. Section 1 Properties of `Φ` and `\mathcal{E}` -/

section PotentialProperties

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isBoundedBilinearMap_eval (A : V →L[ℝ] StrongDual ℝ V) :
    IsBoundedBilinearMap ℝ (fun p : V × V ↦ A p.1 p.2) where
  add_left x₁ x₂ y := by simp
  smul_left c x y := by simp
  add_right x y₁ y₂ := by simp
  smul_right c x y := by simp
  bound := ⟨max ‖A‖ 1, by positivity, fun x y ↦ by
    calc ‖A x y‖ ≤ ‖A x‖ * ‖y‖ := (A x).le_opNorm y
      _ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by gcongr; exact A.le_opNorm x
      _ ≤ max ‖A‖ 1 * ‖x‖ * ‖y‖ := by gcongr; exact le_max_left _ _⟩

/-- If `F` is `C¹`, then `potential A F` is `C¹` on `V`. -/
theorem potential_contDiff (A : V →L[ℝ] StrongDual ℝ V) {F : V → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (potential A F) := by
  have hbilin : ContDiff ℝ 1 (fun p : V × V ↦ A p.1 p.2) :=
    (isBoundedBilinearMap_eval A).contDiff
  have hquad : ContDiff ℝ 1 (fun v : V ↦ (1 / 2 : ℝ) * A v v) :=
    contDiff_const.mul (hbilin.comp (contDiff_id.prodMk contDiff_id))
  convert hquad.add hF
  simp [potential_apply]

/-- If `A` is symmetric and positive semidefinite and `F` is convex on `V`, then `potential A F`
is convex on `V`. -/
theorem potential_convexOn {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : ConvexOn ℝ univ F) : ConvexOn ℝ univ (potential A F) := by
  have hquad : ConvexOn ℝ univ (fun v : V ↦ (1 / 2 : ℝ) * A v v) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hexp1 : A (a • x + b • y) (a • x + b • y) =
        a ^ 2 * A x x + 2 * a * b * A x y + b ^ 2 * A y y := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hAsymm y x]
      ring
    have hexp2 : A (x - y) (x - y) = A x x - 2 * A x y + A y y := by
      simp only [map_sub, sub_apply, hAsymm y x]
      ring
    have hdiff : (a * ((1 / 2 : ℝ) * A x x) + b * ((1 / 2 : ℝ) * A y y)) -
        (1 / 2 : ℝ) * A (a • x + b • y) (a • x + b • y) =
        (1 / 2 : ℝ) * a * b * A (x - y) (x - y) := by
      rw [hexp1, hexp2]
      linear_combination -(1 / 2 * a * A x x + 1 / 2 * b * A y y) * hab
    have hpos : 0 ≤ (1 / 2 : ℝ) * a * b * A (x - y) (x - y) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) (hAnonneg (x - y))
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [potential_apply, smul_eq_mul]
  have hq := hquad.2 (mem_univ x) (mem_univ y) ha hb hab
  have hf := hF.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hq hf
  linarith

/-- Fréchet differentiability of `potential A F` with derivative `A v + f v` at `v`. -/
theorem hasFDerivAt_potential {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hF : IsConvexPotential f F) (v : V) :
    HasFDerivAt (potential A F) (A v + f v) v := by
  have hA_quad : HasFDerivAt (fun x : V ↦ (1 / 2 : ℝ) * A x x) (A v) v := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : V) (div_pos (mul_pos two_pos hc)
      (add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one))] with h hh
    rw [mem_ball_zero_iff] at hh
    have hdiff : (1 / 2 : ℝ) * A (v + h) (v + h) - (1 / 2 : ℝ) * A v v - A v h =
        (1 / 2 : ℝ) * A h h := by
      simp only [map_add, add_apply, hAsymm h v]
      ring
    rw [hdiff, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm : ‖A h h‖ ≤ (‖A‖ + 1) * ‖h‖ * ‖h‖ := by
      calc ‖A h h‖ ≤ ‖A h‖ * ‖h‖ := (A h).le_opNorm h
        _ ≤ ‖A‖ * ‖h‖ * ‖h‖ := by gcongr; exact A.le_opNorm h
        _ ≤ (‖A‖ + 1) * ‖h‖ * ‖h‖ := by gcongr; linarith
    calc (1 / 2 : ℝ) * ‖A h h‖
        ≤ (1 / 2 : ℝ) * ((‖A‖ + 1) * ‖h‖ * ‖h‖) := by gcongr
      _ = ((1 / 2 : ℝ) * ((‖A‖ + 1) * ‖h‖)) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
        gcongr
        have hlt : (‖A‖ + 1) * ‖h‖ < 2 * c :=
          (lt_div_iff₀' (add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one)).mp hh
        linarith
  convert hA_quad.add (hF.hasFDerivAt v)
  ext x
  simp [potential_apply]

/-- The Fréchet derivative of `potential A F` at `v` is `A v + f v`. -/
theorem fderiv_potential_eq {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hF : IsConvexPotential f F) (v : V) :
    fderiv ℝ (potential A F) v = A v + f v :=
  (hasFDerivAt_potential hAsymm hF v).fderiv

/-- Subgradient / tangent-plane inequality for the `C¹` convex potential `Φ = potential A F`:
`Φ(x) + (A x + f x)(y - x) ≤ Φ(y)`. -/
theorem potential_sub_potential_ge_fderiv {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V}
    {F : V → ℝ} (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) (x y : V) :
    potential A F x + (A x + f x) (y - x) ≤ potential A F y := by
  have hΦ_conv : ConvexOn ℝ univ (potential A F) :=
    potential_convexOn hAsymm hAnonneg hF.convexOn
  let g : ℝ → ℝ := fun t ↦ potential A F (AffineMap.lineMap x y t)
  have hg_conv : ConvexOn ℝ univ g := hΦ_conv.comp_affineMap (AffineMap.lineMap x y)
  have hg_deriv : HasDerivAt g ((A x + f x) (y - x)) 0 := by
    have hfderiv : HasFDerivAt (potential A F) (A x + f x) (AffineMap.lineMap x y (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact hasFDerivAt_potential hAsymm hF x
    exact hfderiv.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hslope := hg_conv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
    hg_deriv
  rw [slope_def_field, sub_zero, div_one] at hslope
  dsimp only [g] at hslope
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hslope
  linarith

/-- Monotonicity of `∇Φ = A + f` on `V`: `0 ≤ (A x + f x - (A y + f y))(x - y)`. -/
theorem fderiv_potential_mono {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) (x y : V) :
    0 ≤ (A x + f x - (A y + f y)) (x - y) := by
  have h1 := potential_sub_potential_ge_fderiv hAsymm hAnonneg hF x y
  have h2 := potential_sub_potential_ge_fderiv hAsymm hAnonneg hF y x
  have hsub : y - x = -(x - y) := by abel
  rw [hsub, map_neg] at h1
  simp only [sub_apply]
  linarith

/-- Characterization of global minimizers as stationary points:
`\arg\min Φ = {v : V | A v + f v = 0}`. -/
theorem argMinSet_potential_eq_stationary {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V}
    {F : V → ℝ} (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) :
    argMinSet (potential A F) = {v : V | A v + f v = 0} := by
  ext x
  rw [mem_argMinSet_iff_forall_le, Set.mem_ofPred_eq]
  constructor
  · intro hmin
    have hloc : IsLocalMin (potential A F) x :=
      Filter.Eventually.of_forall hmin
    exact hloc.hasFDerivAt_eq_zero (hasFDerivAt_potential hAsymm hF x)
  · intro hzero y
    have htan := potential_sub_potential_ge_fderiv hAsymm hAnonneg hF x y
    rw [hzero, zero_apply, add_zero] at htan
    exact htan

/-- Any element of `\arg\min Φ` achieves the infimal energy `minEnergy Φ`. -/
theorem energyStar_eq_of_mem_argMinSet {W : Type*} {Φ : W → ℝ} {v : W} (hv : v ∈ argMinSet Φ) :
    minEnergy Φ = Φ v := by
  rw [mem_argMinSet_iff_forall_le] at hv
  rw [minEnergy_def]
  have hbdd : BddBelow (Set.range Φ) := ⟨Φ v, by rintro _ ⟨w, rfl⟩; exact hv w⟩
  exact le_antisymm (csInf_le hbdd (Set.mem_range_self v))
    (le_csInf ⟨Φ v, Set.mem_range_self v⟩ (by rintro _ ⟨w, rfl⟩; exact hv w))

/-- When `\arg\min Φ` is nonempty, `minEnergy Φ ≤ Φ x` for all `x`. -/
theorem energyStar_le_potential {W : Type*} {Φ : W → ℝ} (hne : (argMinSet Φ).Nonempty)
    (x : W) : minEnergy Φ ≤ Φ x := by
  obtain ⟨v, hv⟩ := hne
  rw [energyStar_eq_of_mem_argMinSet hv]
  exact (mem_argMinSet_iff_forall_le.mp hv) x

/-- When `\arg\min (potential A F)` is nonempty, the energy function `energyFn` is everywhere
nonnegative. -/
theorem energyFn_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hne : (argMinSet (potential A F)).Nonempty) (u : ℝ → V) (t : ℝ) :
    0 ≤ energyFn ι A F u t := by
  rw [energyFn_apply]
  have hpot : minEnergy (potential A F) ≤ potential A F (u t) :=
    energyStar_le_potential hne (u t)
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 := by positivity
  linarith

/-- Continuity of `energyFn` on `[0, ∞)` from continuity of `u`, `solVelH ι u`, and `F`. -/
theorem energyFn_continuousOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ} {u : ℝ → V}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn (solVelH ι u) (Ici 0))
    (hF : Continuous F) : ContinuousOn (energyFn ι A F u) (Ici 0) := by
  have hkin : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2) (Ici 0) :=
    continuousOn_const.mul (hv.norm.pow 2)
  have hbilin : Continuous (fun v : V ↦ A v v) :=
    (isBoundedBilinearMap_eval A).continuous.comp (continuous_id.prodMk continuous_id)
  have hpot : ContinuousOn (fun t ↦ potential A F (u t)) (Ici 0) :=
    ((continuous_const.mul hbilin).add hF).comp_continuousOn hu
  exact (hkin.add hpot).sub continuousOn_const

/-- For an energy-class solution and a `C¹` potential `F`, the energy function `energyFn` is
continuous on `[0, ∞)`. -/
theorem IsEnergySolutionClass.continuousOn_energyFn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    {u u' : ℝ → V} {u'' : ℝ → H}
    (hu : IsEnergySolutionClass ι u u' u'') (hF : ContDiff ℝ 1 F) :
    ContinuousOn (energyFn ι A F u) (Ici 0) :=
  energyFn_continuousOn hu.1.continuousOn hu.2.1.continuousOn hF.continuous

end PotentialProperties

/-! ### 4. Standalone Gelfand-Triple Interpolation Conditions `(P)` and `(p₁)` -/

section Interpolation

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Interpolation property `(P)`: for every `ε > 0`, there exists `C > 0` such that
`|v|_H ≤ C ‖v‖_{V'} + ε ‖v‖_V` for all `v ∈ V`. -/
def HasInterpolationP (ι : V →L[ℝ] H) : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ + ε * ‖v‖

/-- Definitional unfolding of `HasInterpolationP`. -/
theorem hasInterpolationP_def (ι : V →L[ℝ] H) :
    HasInterpolationP ι ↔
      ∀ ε > 0, ∃ C > 0, ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ + ε * ‖v‖ :=
  Iff.rfl

/-- Unfolding characterization of `HasInterpolationP`. -/
@[simp, grind =]
theorem hasInterpolationP_iff {ι : V →L[ℝ] H} :
    HasInterpolationP ι ↔
      ∀ ε > 0, ∃ C > 0, ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ + ε * ‖v‖ :=
  Iff.rfl

/-- Hölder interpolation property `(p₁)`: there exist `C > 0` and `θ ∈ (0, 1)` such that
`|v|_H ≤ C ‖v‖_{V'}^{1 - θ} ‖v‖_V^θ` for all `v ∈ V`. -/
def HasHolderInterpolation (ι : V →L[ℝ] H) : Prop :=
  ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1,
    ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ ^ (1 - θ) * ‖v‖ ^ θ

/-- Definitional unfolding of `HasHolderInterpolation`. -/
theorem hasHolderInterpolation_def (ι : V →L[ℝ] H) :
    HasHolderInterpolation ι ↔
      ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ ^ (1 - θ) * ‖v‖ ^ θ :=
  Iff.rfl

/-- Unfolding characterization of `HasHolderInterpolation`. -/
@[simp, grind =]
theorem hasHolderInterpolation_iff {ι : V →L[ℝ] H} :
    HasHolderInterpolation ι ↔
      ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ ^ (1 - θ) * ‖v‖ ^ θ :=
  Iff.rfl

/-- Property `(P)` is equivalent to the sequential property that every sequence bounded in `V`
and strongly convergent in `V'` converges strongly in `H`. -/
theorem hasInterpolationP_iff_seq [CompleteSpace H] (ι : V →L[ℝ] H) :
    HasInterpolationP ι ↔
      ∀ (v : ℕ → V), IsBounded (Set.range v) →
        (∃ w : StrongDual ℝ V, Tendsto (fun n ↦ ι.gelfandDual (ι (v n))) atTop (𝓝 w)) →
        ∃ h : H, Tendsto (fun n ↦ ι (v n)) atTop (𝓝 h) := by
  constructor
  · intro hP v hbdd ⟨w, hw⟩
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hv_le : ∀ n, ‖v n‖ ≤ M := fun n ↦
      (hM₀ (v n) (Set.mem_range_self n)).trans (le_max_left M₀ 1)
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
    obtain ⟨C, hC_pos, hbound⟩ := hP (δ / (4 * M)) (by positivity)
    have hwcauchy : CauchySeq (fun n ↦ ι.gelfandDual (ι (v n))) := hw.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hwcauchy (δ / (2 * C)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hC_step : C * ‖ι.gelfandDual (ι (v m - v n))‖ < δ / 2 := by
      have hsub : ι.gelfandDual (ι (v m - v n)) =
          ι.gelfandDual (ι (v m)) - ι.gelfandDual (ι (v n)) := by
        simp only [map_sub]
      rw [hsub, ← dist_eq_norm]
      calc C * dist (ι.gelfandDual (ι (v m))) (ι.gelfandDual (ι (v n)))
          < C * (δ / (2 * C)) := mul_lt_mul_of_pos_left (hN m hm n hn) hC_pos
        _ = δ / 2 := by field_simp [hC_pos.ne']
    have hM_step : (δ / (4 * M)) * ‖v m - v n‖ ≤ δ / 2 := by
      have htri : ‖v m - v n‖ ≤ 2 * M :=
        (norm_sub_le (v m) (v n)).trans (by linarith [hv_le m, hv_le n])
      calc (δ / (4 * M)) * ‖v m - v n‖ ≤ (δ / (4 * M)) * (2 * M) := by gcongr
        _ = δ / 2 := by field_simp [hM_pos.ne']; norm_num
    calc ‖ι (v m - v n)‖
        ≤ C * ‖ι.gelfandDual (ι (v m - v n))‖ + (δ / (4 * M)) * ‖v m - v n‖ :=
          hbound (v m - v n)
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hC_step hM_step
      _ = δ := add_halves δ
  · intro hseq
    by_contra hnot
    rw [hasInterpolationP_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε_pos, hfail⟩ := hnot
    have hex : ∀ n : ℕ, ∃ u : V, ((n : ℝ) + 1) * ‖ι.gelfandDual (ι u)‖ + ε * ‖u‖ < ‖ι u‖ :=
      fun n ↦ hfail ((n : ℝ) + 1) (by positivity)
    choose u hu using hex
    have hu_pos : ∀ n : ℕ, 0 < ‖u n‖ := by
      intro n
      by_contra hle
      have h0 : u n = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
      have hlt := hu n
      simp [h0] at hlt
    let v : ℕ → V := fun n ↦ (‖u n‖⁻¹) • u n
    have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hu_pos n),
        inv_mul_cancel₀ (hu_pos n).ne']
    have hbdd : IsBounded (Set.range v) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hv_norm n).le⟩
    have hv_ineq : ∀ n : ℕ,
        ((n : ℝ) + 1) * ‖ι.gelfandDual (ι (v n))‖ + ε < ‖ι (v n)‖ := fun n ↦ by
      have hscaled := mul_lt_mul_of_pos_left (hu n) (inv_pos.mpr (hu_pos n))
      have h1 : ‖ι (v n)‖ = ‖u n‖⁻¹ * ‖ι (u n)‖ := by
        simp [v, map_smul, norm_smul]
      have h2 : ‖ι.gelfandDual (ι (v n))‖ = ‖u n‖⁻¹ * ‖ι.gelfandDual (ι (u n))‖ := by
        simp [v, map_smul, norm_smul]
      have h3 : ‖u n‖⁻¹ * (ε * ‖u n‖) = ε := by
        field_simp [(hu_pos n).ne']
      rw [mul_add, mul_left_comm _ ((n : ℝ) + 1), h3, ← h1, ← h2] at hscaled
      exact hscaled
    have hdual_le : ∀ n : ℕ, ‖ι.gelfandDual (ι (v n))‖ ≤ ‖ι‖ / ((n : ℝ) + 1) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hι_le : ‖ι (v n)‖ ≤ ‖ι‖ := by
        calc ‖ι (v n)‖ ≤ ‖ι‖ * ‖v n‖ := ι.le_opNorm (v n)
          _ = ‖ι‖ := by rw [hv_norm n, mul_one]
      have hmul : ((n : ℝ) + 1) * ‖ι.gelfandDual (ι (v n))‖ ≤ ‖ι‖ := by
        linarith [hv_ineq n]
      exact (le_div_iff₀' hn_pos).mpr hmul
    have hlim_zero : Tendsto (fun n ↦ ι.gelfandDual (ι (v n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm hdual_le ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨h, hh⟩ := hseq v hbdd ⟨0, hlim_zero⟩
    have hh_dual : Tendsto (fun n ↦ ι.gelfandDual (ι (v n))) atTop (𝓝 (ι.gelfandDual h)) :=
      (ι.gelfandDual.continuous.tendsto h).comp hh
    have hdual_zero : ι.gelfandDual h = 0 := tendsto_nhds_unique hh_dual hlim_zero
    have hinner_zero : ∀ n : ℕ, ⟪h, ι (v n)⟫_ℝ = 0 := fun n ↦ by
      rw [← ι.gelfandDual_apply h (v n), hdual_zero, zero_apply]
    have hinner_lim : Tendsto (fun n ↦ ⟪h, ι (v n)⟫_ℝ) atTop (𝓝 ⟪h, h⟫_ℝ) :=
      tendsto_const_nhds.inner hh
    have hh0 : h = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      exact tendsto_nhds_unique hinner_lim (Tendsto.congr (fun n ↦ (hinner_zero n).symm)
        tendsto_const_nhds)
    rw [hh0] at hh
    have hnorm_lim : Tendsto (fun n ↦ ‖ι (v n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hh.norm
    have hε_le : ε ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall fun n : ℕ ↦ by
      have hterm_nonneg : 0 ≤ ((n : ℝ) + 1) * ‖ι.gelfandDual (ι (v n))‖ := by positivity
      linarith [hv_ineq n])
    linarith

/-- The Hölder interpolation inequality `(p₁)` implies property `(P)`. -/
theorem HasHolderInterpolation.toHasInterpolationP {ι : V →L[ℝ] H}
    (h : HasHolderInterpolation ι) : HasInterpolationP ι := by
  obtain ⟨C, hC, θ, hθ, hbound⟩ := h
  intro ε hε
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hθ_pos : 0 < θ := hθ.1
  let p : ℝ := (1 - θ)⁻¹
  let q : ℝ := θ⁻¹
  have hp_gt : 1 < p := (one_lt_inv₀ h1θ).mpr (sub_lt_self 1 hθ_pos)
  have hq_pos : 0 < q := inv_pos.mpr hθ_pos
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    simp only [p, q, inv_inv]
    ring
  let D : ℝ := (q * ε) ^ θ
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (mul_pos hq_pos hε) θ
  refine ⟨(C / D) ^ p / p, by positivity, fun v ↦ ?_⟩
  let a : ℝ := (C / D) * ‖ι.gelfandDual (ι v)‖ ^ (1 - θ)
  let b : ℝ := D * ‖v‖ ^ θ
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hyoung := Real.young_inequality_of_nonneg ha hb hpq
  have hab : a * b = C * ‖ι.gelfandDual (ι v)‖ ^ (1 - θ) * ‖v‖ ^ θ := by
    dsimp only [a, b]
    rw [mul_assoc, mul_left_comm (‖ι.gelfandDual (ι v)‖ ^ (1 - θ)) D,
      ← mul_assoc (C / D), div_mul_cancel₀ _ hD_pos.ne']
    ring
  have hap : a ^ p / p = ((C / D) ^ p / p) * ‖ι.gelfandDual (ι v)‖ := by
    dsimp only [a]
    rw [Real.mul_rpow (div_nonneg hC.le hD_pos.le) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ h1θ.ne', Real.rpow_one, mul_div_right_comm]
  have hbq : b ^ q / q = ε * ‖v‖ := by
    dsimp only [b, D]
    rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (mul_pos hq_pos hε).le, ← Real.rpow_mul (norm_nonneg _)]
    simp only [q, mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
    rw [mul_div_right_comm, mul_div_cancel_left₀ _ hq_pos.ne']
  rw [hab, hap, hbq] at hyoung
  exact (hbound v).trans hyoung

end Interpolation

end Papers.arxiv_1608_08760

end
