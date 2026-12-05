module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_1608_08760.DampedEstimates

import PaperLib.Analysis.ODE.ContinuousOpial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Main Asymptotic Convergence Theorems (`arXiv:1608.08760v2`, Theorems 1.1–1.4)

Formalization of the four main theorems (Theorems 1.1–1.4, Section 1 and Section 3) of Balti and
May (`arXiv:1608.08760v2`) on weak and strong long-time convergence and energy decay for the
damped semilinear hyperbolic equation `(E_α)`.

## Main declarations

- `weak_tendsto_and_energy_decay_of_bddAbove`: Theorem 1.1 (`\label{th1}`), weak convergence in
  `V` to an equilibrium `u_∞ ∈ \arg\min Φ` and `o(t^{-2α})` energy decay when
  `(1 + t)^α g ∈ L¹([0, ∞); H)` and `u ∈ L^\infty([0, ∞); H)`.
- `bdd_and_weak_tendsto_and_energy_decay_of_integrable`: Theorem 1.2 (`\label{th2}`),
  `H`-boundedness, weak convergence in `V`, and `o(t^{-2α})` energy decay when
  `(1 + t)^α g ∈ L¹([0, ∞); H)` and `(1 + t)^{3α} |g|^2 ∈ L¹([0, ∞))`.
- `tendsto_of_even_potential`: Theorem 1.3 (`\label{th3}`), strong convergence in `V` to an
  equilibrium `u_∞ ∈ \arg\min Φ` when `Φ` is even, `(1 + t)^α g ∈ L¹([0, ∞); H)`, and
  `(1 + t)^{2α + 1} |g|^2 ∈ L¹([0, ∞))`.
- `tendsto_of_nonempty_interior_argMinSet`: Theorem 1.4 (`\label{th4}`), strong convergence in
  `V` to an equilibrium `u_∞ ∈ \arg\min Φ` under nonempty strong interior of `\arg\min Φ`,
  `(1 + t)^α g ∈ L¹([0, ∞); H)`, and `u ∈ L^\infty([0, ∞); H)` (via Lemma 2.3 `\label{Chill}`).

## Source correspondence

- `main.tex`:
  - Theorem 1.1 (`\label{th1}`, lines 158–169; Section 3, lines 623–625):
    `weak_tendsto_and_energy_decay_of_bddAbove`.
  - Theorem 1.2 (`\label{th2}`, lines 175–181; Section 3, lines 623–625):
    `bdd_and_weak_tendsto_and_energy_decay_of_integrable`.
  - Theorem 1.3 (`\label{th3}`, lines 187–194; Section 3, lines 627–735):
    `tendsto_of_even_potential`.
  - Theorem 1.4 (`\label{th4}`, lines 196–203; Section 2, Lemma 2.3 `\label{Chill}`,
    lines 606–618; Section 3, lines 737–825): `tendsto_of_nonempty_interior_argMinSet`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

/-! ### 1. Theorems 1.1 and 1.2 (Weak Convergence and Energy Decay) -/

section Theorems1And2

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence and `o(t^{-2α})` energy decay under boundedness in `H`: let `u` satisfy
`IsDampedHyperbolicSol` with `ι : V →L[ℝ] H` injective and `argMinSet (potential A F)` nonempty.
Assume `(1 + t)^α • g ∈ L¹([0, ∞); H)` and `ι ∘ u` is bounded on `[0, ∞)`. Then `u(t)` converges
weakly in `V` as `t → ∞` toward some element of `argMinSet (potential A F)`, and
`(1 + t)^{2α} \mathcal{E}(t) → 0` and `t^{2α} \mathcal{E}(t) → 0` as `t → ∞`. -/
theorem weak_tendsto_and_energy_decay_of_bddAbove
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hH_bdd : ∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M)
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    (∃ u_inf ∈ argMinSet (potential A F),
        Tendsto (fun t ↦ toWeakSpace ℝ V (u t)) atTop (𝓝 (toWeakSpace ℝ V u_inf))) ∧
      Tendsto (fun t ↦ (1 + t) ^ (2 * α) * energyFn ι A F u t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ t ^ (2 * α) * energyFn ι A F u t) atTop (𝓝 0) := by
  have h2α_nn : 0 ≤ 2 * α := by linarith [hγ.alpha_nonneg]
  have h2α_lt : 2 * α < 1 + α := by linarith [hγ.alpha_lt_one]
  have hg' : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α / 2) • g t) (Ici 0) := by
    simpa only [show (2 : ℝ) * α / 2 = α by ring] using hg
  obtain ⟨hdiss, hlim1, hlim2⟩ :=
    energy_decay_and_dissipation hγ hA hF hne h2α_nn h2α_lt hg' (Or.inl hH_bdd) hsol
  have hdiss' : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
    simpa only [two_mul, add_sub_cancel_right] using hdiss
  have hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))) :=
    tendsto_potential_of_tendsto_rpow_energyFn hne h2α_nn hlim1
  exact ⟨weak_tendsto_of_dissipation hι hγ hA hF hne hg hdiss' hΦ_lim hsol, hlim1, hlim2⟩

/-- Boundedness, weak convergence, and `o(t^{-2α})` energy decay under square-integrable forcing:
let `u` satisfy `IsDampedHyperbolicSol` with `ι : V →L[ℝ] H` injective and
`argMinSet (potential A F)` nonempty. Assume `(1 + t)^α • g ∈ L¹([0, ∞); H)` and
`(1 + t)^{3α} ‖g‖^2 ∈ L¹([0, ∞))`. Then `ι ∘ u` is bounded in `H`, `u(t)` converges weakly in `V`
as `t → ∞` toward some element of `argMinSet (potential A F)`, and `(1 + t)^{2α} \mathcal{E}(t)`
and `t^{2α} \mathcal{E}(t)` converge to `0` as `t → ∞`. -/
theorem bdd_and_weak_tendsto_and_energy_decay_of_integrable
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hg2 : IntegrableOn (fun t ↦ (1 + t) ^ (3 * α) * ‖g t‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    (∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∧
      (∃ u_inf ∈ argMinSet (potential A F),
        Tendsto (fun t ↦ toWeakSpace ℝ V (u t)) atTop (𝓝 (toWeakSpace ℝ V u_inf))) ∧
      Tendsto (fun t ↦ (1 + t) ^ (2 * α) * energyFn ι A F u t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ t ^ (2 * α) * energyFn ι A F u t) atTop (𝓝 0) := by
  have h2α_nn : 0 ≤ 2 * α := by linarith [hγ.alpha_nonneg]
  have h2α_lt : 2 * α < 1 + α := by linarith [hγ.alpha_lt_one]
  have hg' : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α / 2) • g t) (Ici 0) := by
    simpa only [show (2 : ℝ) * α / 2 = α by ring] using hg
  have hg2' : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α + α) * ‖g t‖ ^ 2) (Ici 0) := by
    simpa only [show (2 : ℝ) * α + α = 3 * α by ring] using hg2
  obtain ⟨hdiss, hlim1, hlim2⟩ :=
    energy_decay_and_dissipation hγ hA hF hne h2α_nn h2α_lt hg' (Or.inr hg2') hsol
  have hdiss' : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
    simpa only [two_mul, add_sub_cancel_right] using hdiss
  have hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))) :=
    tendsto_potential_of_tendsto_rpow_energyFn hne h2α_nn hlim1
  obtain ⟨hH_bdd, _⟩ := exists_tendsto_norm_embed_sub_of_mem_argMinSet hγ hA hF hne hg hdiss' hsol
  exact ⟨hH_bdd, weak_tendsto_of_dissipation hι hγ hA hF hne hg hdiss' hΦ_lim hsol, hlim1, hlim2⟩

end Theorems1And2

/-! ### 2. Theorem 1.3 (Strong Convergence for Even Convex Potential) -/

section Theorem3

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma zero_mem_argMinSet_of_even
    {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF_conv : ConvexOn ℝ univ F)
    (hΦ_even : ∀ v : V, potential A F (-v) = potential A F v) :
    (0 : V) ∈ argMinSet (potential A F) := by
  rw [mem_argMinSet_iff_forall_le]
  intro v
  have hconv := potential_convexOn hAsymm hAnonneg hF_conv
  have h0 := hconv.2 (mem_univ v) (mem_univ (-v)) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by simp
  rw [hmid, smul_eq_mul, smul_eq_mul, hΦ_even v] at h0
  linarith

private lemma energyFn_sub_energyFn_le_tail
    {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T))
    (hg2_α : IntegrableOn (fun s ↦ (1 + s) ^ α * ‖g s‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'')
    {t τ : ℝ} (ht0_t : t0 ≤ t) (htτ : t ≤ τ) :
    energyFn ι A F u τ - energyFn ι A F u t ≤
      (1 / (4 * K)) * ∫ s in Ioi t, (1 + s) ^ α * ‖g s‖ ^ 2 := by
  have ht_nn : 0 ≤ t := hγ.t0_nonneg.trans ht0_t
  have hτ_nn : 0 ≤ τ := ht_nn.trans htτ
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn hg_loc
  have hftc := hE_w11.integral_eq_sub ht_nn hτ_nn
  have hint_lhs : IntervalIntegrable
      (fun s ↦ -γ s * ‖solVelH ι u s‖ ^ 2 + ⟪g s, solVelH ι u s⟫_ℝ) volume t τ :=
    hE_w11.intervalIntegrable ht_nn hτ_nn
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (1 / (4 * K)) * ((1 + s) ^ α * ‖g s‖ ^ 2)) volume t τ :=
    intervalIntegrable_continuousOn_mul_integrableOn ht_nn htτ
      (continuousOn_const (c := 1 / (4 * K))) hg2_α
  have hmono : ∫ s in t..τ, (-γ s * ‖solVelH ι u s‖ ^ 2 + ⟪g s, solVelH ι u s⟫_ℝ) ≤
      ∫ s in t..τ, (1 / (4 * K)) * ((1 + s) ^ α * ‖g s‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on htτ hint_lhs hint_rhs fun s hs ↦ ?_
    have hs_t0 : t0 ≤ s := ht0_t.trans hs.1
    have h1s : 0 < 1 + s := by linarith [ht_nn, hs.1]
    have hγs : 0 < γ s := hγ.pos_of_ge hs_t0
    have hcs : ⟪g s, solVelH ι u s⟫_ℝ ≤ ‖g s‖ * ‖solVelH ι u s‖ := real_inner_le_norm _ _
    have hquad := complete_square_neg_add_le (a := γ s) (b := ‖g s‖)
      (x := ‖solVelH ι u s‖) hγs
    have hlb : K / (1 + s) ^ α ≤ γ s := hγ.lower_bound hs_t0
    have hinv_γ : 1 / (4 * γ s) ≤ (1 / (4 * K)) * (1 + s) ^ α := by
      have hK_pos := hγ.K_pos
      have hrpow_pos : 0 < (1 + s) ^ α := Real.rpow_pos_of_pos h1s α
      rw [one_div, one_div]
      calc (4 * γ s)⁻¹ ≤ (4 * (K / (1 + s) ^ α))⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = (4 * K)⁻¹ * (1 + s) ^ α := by field_simp [hK_pos.ne', hrpow_pos.ne']
    have hsq_rhs : ‖g s‖ ^ 2 / (4 * γ s) ≤ (1 / (4 * K)) * ((1 + s) ^ α * ‖g s‖ ^ 2) := by
      rw [div_eq_mul_inv, mul_comm (‖g s‖ ^ 2)]
      calc (4 * γ s)⁻¹ * ‖g s‖ ^ 2 ≤ ((1 / (4 * K)) * (1 + s) ^ α) * ‖g s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by simpa only [one_div] using hinv_γ) (sq_nonneg _)
        _ = (1 / (4 * K)) * ((1 + s) ^ α * ‖g s‖ ^ 2) := by ring
    linarith
  have h_int_tail : ∫ s in t..τ, (1 / (4 * K)) * ((1 + s) ^ α * ‖g s‖ ^ 2) ≤
      (1 / (4 * K)) * ∫ s in Ioi t, (1 + s) ^ α * ‖g s‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htτ]
    have hK_nn : 0 ≤ 1 / (4 * K) := by have := hγ.K_pos; positivity
    refine mul_le_mul_of_nonneg_left ?_ hK_nn
    exact setIntegral_mono_set
      (hg2_α.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_nn)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [ht_nn, mem_Ioi.mp hs]) _) (sq_nonneg _))
      Ioc_subset_Ioi_self.eventuallySubset
  linarith

private lemma intervalIntegral_rpow_mul_tail_le
    {α τ₀ N : ℝ} (hα : 0 ≤ α) (hτ₀_nn : 0 ≤ τ₀) (hτ₀N : τ₀ ≤ N)
    {g : ℝ → ℝ} (hg2_α : IntegrableOn (fun s ↦ (1 + s) ^ α * g s) (Ici 0))
    (hg2_2α1 : IntegrableOn (fun s ↦ (1 + s) ^ (2 * α + 1) * g s) (Ici 0))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) :
    ∫ t in τ₀..N, (1 + t) ^ α * ∫ s in Ioi t, (1 + s) ^ α * g s ≤
      (2 / (α + 1)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s := by
  let ψ : ℝ → ℝ := fun s ↦ (1 + s) ^ α * g s
  let G : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, ψ s
  have hG_w11 := (tail_integral_w11 hg2_α).2
  let Λ : ℝ → ℝ := fun t ↦ ((1 + t) ^ (α + 1) - (1 + τ₀) ^ (α + 1)) / (α + 1)
  have hα1_pos : 0 < α + 1 := by linarith
  have hΛ_w11 : IsLocallyW11On Λ (fun t ↦ (1 + t) ^ α) := by
    have h1 := isLocallyW11On_const_mul_one_add_rpow ((α + 1)⁻¹) (α + 1)
    have hsub := h1.sub_const ((1 + τ₀) ^ (α + 1) / (α + 1))
    have hfin : IsLocallyW11On Λ (fun t ↦ (α + 1)⁻¹ * (α + 1) * (1 + t) ^ (α + 1 - 1)) :=
      hsub.congr_on_Ici fun t _ ↦ by dsimp only [Λ]; ring
    have heq_deriv : (fun t ↦ (α + 1)⁻¹ * (α + 1) * (1 + t) ^ (α + 1 - 1)) =
        fun t ↦ (1 + t) ^ α := by
      ext t
      rw [inv_mul_cancel₀ hα1_pos.ne', one_mul, add_sub_cancel_right]
    rwa [heq_deriv] at hfin
  have hibp :=
    (hΛ_w11.absolutelyContinuousOnInterval hτ₀_nn
      hτ₀N).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hG_w11.absolutelyContinuousOnInterval hτ₀_nn hτ₀N)
      (ae_restrict_Ioi_of_uIoc hΛ_w11.ae_hasDerivAt hτ₀_nn hτ₀N)
      (ae_restrict_Ioi_of_uIoc hG_w11.ae_hasDerivAt hτ₀_nn hτ₀N)
  have hΛ_τ₀ : Λ τ₀ = 0 := by simp [Λ]
  have hG_nn : ∀ t ≥ 0, 0 ≤ G t := fun t ht ↦
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht, mem_Ioi.mp hs]) _)
        (hg_nn s (ht.trans_lt hs).le)
  have hΛ_le : ∀ t ≥ τ₀, Λ t ≤ (1 + t) ^ (α + 1) / (α + 1) := fun t _ ↦ by
    dsimp only [Λ]
    have hpow_nn : 0 ≤ (1 + τ₀) ^ (α + 1) := Real.rpow_nonneg (by linarith) _
    exact div_le_div_of_nonneg_right (by linarith) hα1_pos.le
  have hI1 : Λ N * G N ≤ (1 / (α + 1)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s := by
    have hpow_N : (1 + N) ^ (α + 1) * G N ≤ ∫ s in Ioi N, (1 + s) ^ (2 * α + 1) * g s := by
      rw [← MeasureTheory.integral_const_mul]
      have hψ_IoiN : IntegrableOn ψ (Ioi N) :=
        hg2_α.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (hτ₀_nn.trans hτ₀N)))
      have h2_IoiN : IntegrableOn (fun s ↦ (1 + s) ^ (2 * α + 1) * g s) (Ioi N) :=
        hg2_2α1.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (hτ₀_nn.trans hτ₀N)))
      refine setIntegral_mono_ae_restrict (hψ_IoiN.const_mul ((1 + N) ^ (α + 1))) h2_IoiN ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsN : N < s := hs
      have h1N : 0 ≤ 1 + N := by linarith [hτ₀_nn, hτ₀N]
      have h1s : 0 < 1 + s := by linarith
      have hpow_le : (1 + N) ^ (α + 1) ≤ (1 + s) ^ (α + 1) :=
        Real.rpow_le_rpow h1N (by linarith) hα1_pos.le
      have hpow_add : (1 + s) ^ (α + 1) * (1 + s) ^ α = (1 + s) ^ (2 * α + 1) := by
        rw [← Real.rpow_add h1s]; congr 1; ring
      have hψ_nn : 0 ≤ ψ s := mul_nonneg (Real.rpow_nonneg h1s.le _) (hg_nn s (by linarith))
      calc (1 + N) ^ (α + 1) * ψ s ≤ (1 + s) ^ (α + 1) * ψ s :=
            mul_le_mul_of_nonneg_right hpow_le hψ_nn
        _ = (1 + s) ^ (2 * α + 1) * g s := by dsimp only [ψ]; rw [← mul_assoc, hpow_add]
    have hIoiN_le : ∫ s in Ioi N, (1 + s) ^ (2 * α + 1) * g s ≤
        ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s :=
      setIntegral_mono_set hg2_2α1
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (hg_nn s hs))
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (hτ₀_nn.trans hτ₀N))).eventuallySubset
    calc Λ N * G N ≤ ((1 + N) ^ (α + 1) / (α + 1)) * G N :=
          mul_le_mul_of_nonneg_right (hΛ_le N hτ₀N) (hG_nn N (hτ₀_nn.trans hτ₀N))
      _ = (1 / (α + 1)) * ((1 + N) ^ (α + 1) * G N) := by ring
      _ ≤ (1 / (α + 1)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s :=
          mul_le_mul_of_nonneg_left (hpow_N.trans hIoiN_le) (by positivity)
  have hI2 : -∫ t in τ₀..N, Λ t * (-ψ t) ≤
      (1 / (α + 1)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s := by
    have hneg_eq : -∫ t in τ₀..N, Λ t * (-ψ t) = ∫ t in τ₀..N, Λ t * ψ t := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg_eq]
    have hint_L : IntervalIntegrable (fun t ↦ Λ t * ψ t) volume τ₀ N :=
      intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτ₀N
        (hΛ_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))) hg2_α
    have hint_R : IntervalIntegrable
        (fun t ↦ (1 / (α + 1)) * ((1 + t) ^ (2 * α + 1) * g t)) volume τ₀ N :=
      intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτ₀N
        (continuousOn_const (c := 1 / (α + 1))) hg2_2α1
    have h_mono : ∫ t in τ₀..N, Λ t * ψ t ≤
        ∫ t in τ₀..N, (1 / (α + 1)) * ((1 + t) ^ (2 * α + 1) * g t) := by
      refine intervalIntegral.integral_mono_on hτ₀N hint_L hint_R fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := hτ₀_nn.trans ht.1
      have h1t : 0 < 1 + t := by linarith
      have hψ_nn : 0 ≤ ψ t := mul_nonneg (Real.rpow_nonneg h1t.le _) (hg_nn t ht_nn)
      have hpow_add : (1 + t) ^ (α + 1) * (1 + t) ^ α = (1 + t) ^ (2 * α + 1) := by
        rw [← Real.rpow_add h1t]; congr 1; ring
      calc Λ t * ψ t ≤ ((1 + t) ^ (α + 1) / (α + 1)) * ψ t :=
            mul_le_mul_of_nonneg_right (hΛ_le t ht.1) hψ_nn
        _ = (1 / (α + 1)) * ((1 + t) ^ (α + 1) * (1 + t) ^ α * g t) := by
            dsimp only [ψ]; ring
        _ = (1 / (α + 1)) * ((1 + t) ^ (2 * α + 1) * g t) := by rw [hpow_add]
    refine h_mono.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ₀N]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_set hg2_2α1
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (hg_nn s hs))
      (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
  have heq_LHS : ∫ t in τ₀..N, (1 + t) ^ α * G t = Λ N * G N - ∫ t in τ₀..N, Λ t * (-ψ t) := by
    rw [hibp, hΛ_τ₀, zero_mul, sub_zero]
    ring
  dsimp only [ψ, G] at heq_LHS hI1 hI2 ⊢
  have h2_eq : 2 / (α + 1) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s =
      1 / (α + 1) * (∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s) +
        1 / (α + 1) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * g s := by ring
  linarith

omit [InnerProductSpace ℝ H] in
private lemma tendsto_norm_embed_of_cauchy_tail [CompleteSpace H]
    {x : ℝ → H} {κ : ℝ → ℝ} {τ₀ l : ℝ}
    (hl : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 (l ^ 2)))
    (hκ_int : IntegrableOn κ (Ioi τ₀))
    (hκ_nn : ∀ t ≥ τ₀, 0 ≤ κ t)
    (hest : ∀ t τ : ℝ, τ₀ ≤ t → t ≤ τ →
      (1 / 2 : ℝ) * ‖x t - x τ‖ ^ 2 ≤ ‖x t‖ ^ 2 - ‖x τ‖ ^ 2 + ∫ s in t..τ, κ s) :
    ∃ h_lim : H, Tendsto x atTop (𝓝 h_lim) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h1 : ∀ᶠ t in atTop, |‖x t‖ ^ 2 - l ^ 2| < ε ^ 2 / 8 := by
    have hlim := (Metric.tendsto_nhds.mp hl) (ε ^ 2 / 8) (by positivity)
    filter_upwards [hlim] with t ht
    simpa only [Real.dist_eq] using ht
  have htail_lim : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, κ s) atTop (𝓝 0) := by
    have heq : ∀ t ≥ τ₀, ∫ s in Ioi t, κ s =
        (∫ s in Ioi τ₀, κ s) - ∫ s in τ₀..t, κ s := fun t ht ↦ by
      have hunion : Ioi τ₀ = Ioc τ₀ t ∪ Ioi t := by
        ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
        constructor
        · intro hs
          rcases le_or_gt s t with h | h
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr h
        · rintro (⟨hs, _⟩ | hs)
          · exact hs
          · exact ht.trans_lt hs
      have hsplit : ∫ s in Ioi τ₀, κ s = (∫ s in Ioc τ₀ t, κ s) + ∫ s in Ioi t, κ s := by
        conv_lhs => rw [hunion]
        exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
          measurableSet_Ioi (hκ_int.mono_set Ioc_subset_Ioi_self)
          (hκ_int.mono_set (Ioi_subset_Ioi ht))
      rw [intervalIntegral.integral_of_le ht]
      linarith
    have hprim : Tendsto (fun t : ℝ ↦ ∫ s in τ₀..t, κ s) atTop (𝓝 (∫ s in Ioi τ₀, κ s)) :=
      intervalIntegral_tendsto_integral_Ioi τ₀ hκ_int tendsto_id
    have hsub : Tendsto (fun t : ℝ ↦ (∫ s in Ioi τ₀, κ s) - ∫ s in τ₀..t, κ s) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi τ₀, κ s)).sub hprim
    exact hsub.congr' (by filter_upwards [eventually_ge_atTop τ₀] with t ht; exact (heq t ht).symm)
  have h2 : ∀ᶠ t in atTop, ∫ s in Ioi t, κ s < ε ^ 2 / 4 :=
    htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h1.and (h2.and (eventually_ge_atTop τ₀)))
  refine ⟨T, fun t ht τ hτ ↦ ?_⟩
  wlog htτ : t ≤ τ generalizing t τ
  · rw [dist_comm]
    exact this τ hτ t ht (le_of_not_ge htτ)
  have ht_T := hT t ht
  have hτ_T := hT τ hτ
  have h_est := hest t τ ht_T.2.2 htτ
  have hdiff_le : ‖x t‖ ^ 2 - ‖x τ‖ ^ 2 < ε ^ 2 / 4 := by
    have ha := (abs_lt.mp ht_T.1).2
    have hb := (abs_lt.mp hτ_T.1).1
    linarith
  have hint_le : ∫ s in t..τ, κ s ≤ ∫ s in Ioi t, κ s := by
    rw [intervalIntegral.integral_of_le htτ]
    exact setIntegral_mono_set (hκ_int.mono_set (Ioi_subset_Ioi ht_T.2.2))
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hκ_nn s (ht_T.2.2.trans hs.le))
      Ioc_subset_Ioi_self.eventuallySubset
  have hsq_lt : ‖x t - x τ‖ ^ 2 < ε ^ 2 := by linarith
  have hnorm_lt : ‖x t - x τ‖ < ε := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  simpa only [dist_eq_norm] using hnorm_lt

/-- Strong convergence in `V` for an even convex potential: let `u` satisfy `IsDampedHyperbolicSol`
with `ι : V →L[ℝ] H` injective. Assume `potential A F (-v) = potential A F v` for all `v : V`,
`(1 + t)^α • g ∈ L¹([0, ∞); H)`, and `(1 + t)^{2α + 1} ‖g‖^2 ∈ L¹([0, ∞))`. Then there exists
`u_inf ∈ argMinSet (potential A F)` such that `u(t) → u_inf` strongly in `V` as `t → ∞`. -/
theorem tendsto_of_even_potential
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hΦ_even : ∀ v : V, potential A F (-v) = potential A F v)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hg2 : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α + 1) * ‖g t‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∃ u_inf ∈ argMinSet (potential A F), Tendsto u atTop (𝓝 u_inf) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have h0_mem : (0 : V) ∈ argMinSet (potential A F) :=
    zero_mem_argMinSet_of_even hA.symm hA.nonneg hF.convexOn hΦ_even
  have hne : (argMinSet (potential A F)).Nonempty := ⟨0, h0_mem⟩
  have h3α_le : 3 * α ≤ 2 * α + 1 := by linarith [hγ.alpha_lt_one]
  have hg2_3α : IntegrableOn (fun t ↦ (1 + t) ^ (3 * α) * ‖g t‖ ^ 2) (Ici 0) :=
    integrableOn_rpow_mul_sq_of_le h3α_le hg2
  have hα_le : α ≤ 2 * α + 1 := by linarith [hγ.alpha_nonneg]
  have hg2_α : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖g t‖ ^ 2) (Ici 0) :=
    integrableOn_rpow_mul_sq_of_le hα_le hg2
  obtain ⟨⟨M0, hM0⟩, ⟨u_inf, hu_inf, hw⟩, hlim1, _⟩ :=
    bdd_and_weak_tendsto_and_energy_decay_of_integrable hι hγ hA hF hne hg hg2_3α hsol
  have h2α_nn : 0 ≤ 2 * α := by linarith [hγ.alpha_nonneg]
  have h2α_lt : 2 * α < 1 + α := by linarith [hγ.alpha_lt_one]
  have hg' : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α / 2) • g t) (Ici 0) := by
    simpa only [show (2 : ℝ) * α / 2 = α by ring] using hg
  obtain ⟨hdiss_raw, _, _⟩ :=
    energy_decay_and_dissipation hγ hA hF hne h2α_nn h2α_lt hg' (Or.inr (by
      simpa only [show (2 : ℝ) * α + α = 3 * α by ring] using hg2_3α)) hsol
  have hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
    simpa only [two_mul, add_sub_cancel_right] using hdiss_raw
  obtain ⟨_, hdist⟩ := exists_tendsto_norm_embed_sub_of_mem_argMinSet hγ hA hF hne hg hdiss hsol
  obtain ⟨l, hl⟩ := hdist 0 h0_mem
  have hl_sq : Tendsto (fun t ↦ ‖ι (u t)‖ ^ 2) atTop (𝓝 (l ^ 2)) := by
    simpa only [sub_zero] using hl.pow 2
  have hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))) :=
    tendsto_potential_of_tendsto_rpow_energyFn hne h2α_nn hlim1
  obtain ⟨hg_norm_w, hg_l1_0⟩ := integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg
  have hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T) := fun T _ ↦
    hg_l1_0.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  obtain ⟨τ₀, hτ₀_t0, hkernel⟩ := dampedKernel_integrableOn hγ
  have hτ₀_nn : 0 ≤ τ₀ := hγ.t0_nonneg.trans hτ₀_t0
  let M : ℝ := max M0 0
  have hM_bd : ∀ t ≥ 0, ‖ι (u t)‖ ≤ M := fun t ht ↦ (hM0 t ht).trans (le_max_left _ _)
  let G : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, (1 + s) ^ α * ‖g s‖ ^ 2
  let ω : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 + (2 * M) * ‖g t‖ +
    (1 / (4 * K)) * G t
  let Q0 : ℝ := ‖solVelH ι u τ₀‖ * (2 * M)
  let κ : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in τ₀..t, γ s) * Q0 +
    ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ω s
  have hG_w11 := (tail_integral_w11 hg2_α).2
  have hG_nn : ∀ t ≥ 0, 0 ≤ G t := fun t ht ↦
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht, mem_Ioi.mp hs]) _) (sq_nonneg _)
  have hω_nn : ∀ t ≥ 0, 0 ≤ ω t := fun t ht ↦
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by have := hγ.K_pos; positivity) (hG_nn t ht))
  have hω_loc : LocallyIntegrableOn ω (Ici τ₀) := by
    have h1 : LocallyIntegrableOn (fun t ↦ (3 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2) (Ici τ₀) :=
      ((continuousOn_const.mul ((hsol.energySolutionClass.2.1.continuousOn.mono
        (Ici_subset_Ici.mpr hτ₀_nn)).norm.pow 2)).locallyIntegrableOn measurableSet_Ici)
    have h2 : LocallyIntegrableOn (fun t ↦ (2 * M) * ‖g t‖) (Ici τ₀) :=
      (IntegrableOn.mono_set (hg_l1_0.norm.const_mul (2 * M))
        (Ici_subset_Ici.mpr hτ₀_nn)).locallyIntegrableOn
    have h3 : LocallyIntegrableOn (fun t ↦ (1 / (4 * K)) * G t) (Ici τ₀) :=
      ((continuousOn_const.mul (hG_w11.continuousOn.mono
        (Ici_subset_Ici.mpr hτ₀_nn))).locallyIntegrableOn measurableSet_Ici)
    exact (h1.add h2).add h3
  have hest : ∀ t τ : ℝ, τ₀ ≤ t → t ≤ τ →
      (1 / 2 : ℝ) * ‖ι (u t - u τ)‖ ^ 2 ≤ ‖ι (u t)‖ ^ 2 - ‖ι (u τ)‖ ^ 2 + ∫ s in t..τ, κ s := by
    intro t τ hτ₀_t htτ
    have hτ_nn : 0 ≤ τ := hτ₀_nn.trans (hτ₀_t.trans htτ)
    let p : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖ι (u s - (-u τ))‖ ^ 2
    let p' : ℝ → ℝ := fun s ↦ ⟪solVelH ι u s, ι (u s - (-u τ))⟫_ℝ
    have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq (-u τ)
    have hp'_w11 := hsol.energySolutionClass.isLocallyW11On_inner_vel_sub (-u τ)
    have hq_id : ∀ s : ℝ, p s - 2 * ‖ι (u τ)‖ ^ 2 =
        ‖ι (u s)‖ ^ 2 - ‖ι (u τ)‖ ^ 2 - (1 / 2 : ℝ) * ‖ι (u s - u τ)‖ ^ 2 := fun s ↦ by
      dsimp only [p]
      rw [sub_neg_eq_add, ι.map_add, ι.map_sub, norm_add_sq_real, norm_sub_sq_real]
      ring
    let ρ : ℝ → ℝ := fun s ↦ Set.indicator (Iic τ) ω s +
      Set.indicator (Ioi τ) (fun r ↦ max (deriv p' r + γ r * p' r) 0) s
    have hρ_loc : LocallyIntegrableOn ρ (Ici τ₀) := by
      have hind1 : LocallyIntegrableOn (Set.indicator (Iic τ) ω) (Ici τ₀) := by
        intro x hx
        obtain ⟨U, hU_mem, hU_int⟩ := hω_loc x hx
        exact ⟨U, hU_mem, hU_int.indicator measurableSet_Iic⟩
      have hderiv_loc : LocallyIntegrableOn (fun r ↦ max (deriv p' r + γ r * p' r) 0)
          (Ici τ₀) := by
        intro x hx
        let b : ℝ := x + 1
        have hab : τ₀ ≤ b := by dsimp [b]; linarith [mem_Ici.mp hx]
        have hdp_int : IntegrableOn (deriv p') (Ioo τ₀ b) := by
          have hae_eq : deriv p' =ᵐ[volume.restrict (Ioo τ₀ b)]
              fun r ↦ ⟪u'' r, ι (u r - (-u τ))⟫_ℝ + ‖solVelH ι u r‖ ^ 2 :=
            ae_restrict_of_ae_restrict_of_subset (fun _ hr ↦ lt_of_le_of_lt hτ₀_nn hr.1)
              hp'_w11.ae_deriv_eq
          have hint_ab : IntegrableOn (fun r ↦ ⟪u'' r, ι (u r - (-u τ))⟫_ℝ + ‖solVelH ι u r‖ ^ 2)
              (Ioo τ₀ b) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
              (hp'_w11.intervalIntegrable hτ₀_nn (hτ₀_nn.trans hab))
          exact hint_ab.congr hae_eq.symm
        have hγp'_int : IntegrableOn (fun r ↦ γ r * p' r) (Ioo τ₀ b) :=
          ((hγ.w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))).mul
            (hp'_w11.continuousOn.mono (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr hτ₀_nn)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hmax_int : IntegrableOn (fun r ↦ max (deriv p' r + γ r * p' r) 0) (Ico τ₀ b) :=
          IntegrableOn.congr_set_ae
            ((hdp_int.add hγp'_int).sup (integrableOn_const (C := (0 : ℝ))
              (hs := measure_Ioo_lt_top.ne))) Ioo_ae_eq_Ico.symm
        refine ⟨Ioo (x - 1) b ∩ Ici τ₀,
          inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by dsimp [b]; linarith)))
            self_mem_nhdsWithin, hmax_int.mono_set fun r hr ↦ ⟨hr.2, hr.1.2⟩⟩
      have hind2 : LocallyIntegrableOn
          (Set.indicator (Ioi τ) (fun r ↦ max (deriv p' r + γ r * p' r) 0)) (Ici τ₀) := by
        intro x hx
        obtain ⟨U, hU_mem, hU_int⟩ := hderiv_loc x hx
        exact ⟨U, hU_mem, hU_int.indicator measurableSet_Ioi⟩
      exact hind1.add hind2
    have hae_ineq : ∀ᵐ s ∂volume.restrict (Ioi τ₀), deriv p' s + γ s * p' s ≤ ρ s := by
      have hp'_deriv := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ₀_nn)
        hp'_w11.ae_deriv_eq
      have hsol_ae := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ₀_nn) hsol.ae_eq
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hp'_deriv, hsol_ae] with s hs hdt hsol_s
      by_cases hsτ : s ≤ τ
      · dsimp only [ρ]
        rw [Set.indicator_of_mem hsτ, Set.indicator_of_notMem (not_lt.mpr hsτ), add_zero, hdt]
        have heval := DFunLike.congr_fun hsol_s (u s - (-u τ))
        simp only [add_apply, ι.gelfandDual_apply, inner_add_left, inner_smul_left,
          starRingEnd_apply, star_trivial] at heval
        have hconv := potential_sub_potential_ge_fderiv hA.symm hA.nonneg hF (u s) (-u τ)
        have hsub_vec : -u τ - u s = -(u s - (-u τ)) := by abel
        rw [hsub_vec, map_neg, hΦ_even (u τ), add_apply] at hconv
        have hE_diff := energyFn_sub_energyFn_le_tail hγ hA hF hg_loc hg2_α hsol
          (hτ₀_t0.trans hs.le) hsτ
        have hpot_diff : potential A F (u τ) - potential A F (u s) ≤
            energyFn ι A F u τ - energyFn ι A F u s + (1 / 2 : ℝ) * ‖solVelH ι u s‖ ^ 2 := by
          simp only [energyFn_apply]
          linarith [show 0 ≤ (1 / 2 : ℝ) * ‖solVelH ι u τ‖ ^ 2 by positivity]
        have hcs_g : ⟪g s, ι (u s - (-u τ))⟫_ℝ ≤ (2 * M) * ‖g s‖ := by
          have hnorm_u : ‖ι (u s - (-u τ))‖ ≤ 2 * M := by
            rw [sub_neg_eq_add, map_add]
            calc ‖ι (u s) + ι (u τ)‖ ≤ ‖ι (u s)‖ + ‖ι (u τ)‖ := norm_add_le _ _
              _ ≤ M + M := add_le_add (hM_bd s (hτ₀_nn.trans hs.le)) (hM_bd τ hτ_nn)
              _ = 2 * M := by ring
          calc ⟪g s, ι (u s - (-u τ))⟫_ℝ ≤ ‖g s‖ * ‖ι (u s - (-u τ))‖ := real_inner_le_norm _ _
            _ ≤ ‖g s‖ * (2 * M) := mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg _)
            _ = (2 * M) * ‖g s‖ := mul_comm _ _
        dsimp only [p', ω]
        linarith
      · have hs_gt : τ < s := lt_of_not_ge hsτ
        dsimp only [ρ]
        rw [Set.indicator_of_notMem hsτ, Set.indicator_of_mem hs_gt, zero_add]
        exact le_max_left _ _
    have hp'_comp : ∀ s ∈ Icc t τ, p' s ≤ κ s := fun s hs ↦ by
      have hs_τ₀ : τ₀ ≤ s := hτ₀_t.trans hs.1
      have hcmp := ODE.damped_deriv_le_of_ac_second_order
        (hγ.w11.continuousOn.mono (Ici_subset_Ici.mpr hτ₀_nn))
        (fun b hb ↦ hp'_w11.absolutelyContinuousOnInterval hτ₀_nn hb.le)
        hρ_loc hae_ineq hs_τ₀
      have hp'0_le : p' τ₀ ≤ Q0 := by
        have hnorm_u : ‖ι (u τ₀ - (-u τ))‖ ≤ 2 * M := by
          rw [sub_neg_eq_add, map_add]
          calc ‖ι (u τ₀) + ι (u τ)‖ ≤ ‖ι (u τ₀)‖ + ‖ι (u τ)‖ := norm_add_le _ _
            _ ≤ M + M := add_le_add (hM_bd τ₀ hτ₀_nn) (hM_bd τ hτ_nn)
            _ = 2 * M := by ring
        calc p' τ₀ ≤ ‖solVelH ι u τ₀‖ * ‖ι (u τ₀ - (-u τ))‖ := real_inner_le_norm _ _
          _ ≤ ‖solVelH ι u τ₀‖ * (2 * M) :=
              mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg _)
      have hρ_eq : ∫ r in τ₀..s, Real.exp (-∫ u in r..s, γ u) * ρ r =
          ∫ r in τ₀..s, Real.exp (-∫ u in r..s, γ u) * ω r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs_τ₀] at hr
        have hrτ : r ≤ τ := hr.2.trans hs.2
        dsimp only [ρ]
        rw [Set.indicator_of_mem hrτ, Set.indicator_of_notMem (not_lt.mpr hrτ), add_zero]
      have h1 : Real.exp (-∫ u in τ₀..s, γ u) * p' τ₀ ≤ Real.exp (-∫ u in τ₀..s, γ u) * Q0 :=
        mul_le_mul_of_nonneg_left hp'0_le (Real.exp_pos _).le
      rw [hρ_eq] at hcmp
      dsimp only [κ]
      linarith
    have hftc_p : p τ - p t = ∫ s in t..τ, p' s :=
      (hp_w11.integral_eq_sub (hτ₀_nn.trans hτ₀_t) hτ_nn).symm
    have hκ_cont : ContinuousOn κ (Icc t τ) := by
      have hω_icc : IntegrableOn ω (Icc τ₀ τ) :=
        hω_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc
      exact (continuousOn_damped_variation (Q0 := Q0) hτ₀_nn (hτ₀_t.trans htτ)
        hγ.w11.continuousOn hω_icc).mono (Icc_subset_Icc hτ₀_t le_rfl)
    have hint_p' : IntervalIntegrable p' volume t τ :=
      (hp'_w11.continuousOn.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (hτ₀_nn.trans hτ₀_t)))).intervalIntegrable_of_Icc htτ
    have h_int_mono : ∫ s in t..τ, p' s ≤ ∫ s in t..τ, κ s :=
      intervalIntegral.integral_mono_on htτ hint_p' (hκ_cont.intervalIntegrable_of_Icc htτ) hp'_comp
    have hq_t := hq_id t
    have hq_τ := hq_id τ
    rw [sub_self, sub_self, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hq_τ
    linarith
  have hκ_nn : ∀ t ≥ τ₀, 0 ≤ κ t := fun t ht ↦
    add_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (by positivity)))
      (intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hω_nn s (hτ₀_nn.trans hs.1)))
  let I_diss : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2
  let I_g1 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖
  let I_g2 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (2 * α + 1) * ‖g s‖ ^ 2
  have hκ_int : IntegrableOn κ (Ioi τ₀) := by
    refine integrableOn_damped_variation_of_rpow_bound hγ hτ₀_t0
      (fun τ hτ R hR ↦ (hkernel τ hτ).2.1 R hR) (mul_nonneg (norm_nonneg _) (by positivity))
      (fun t ht ↦ hω_nn t (hτ₀_nn.trans ht)) hω_loc
      (B_ψ := (3 / 2 : ℝ) * I_diss + (2 * M) * I_g1 + (1 / (4 * K)) * ((2 / (α + 1)) * I_g2))
      fun N hτ₀N ↦ ?_
    have hint_ω1 : IntervalIntegrable
        (fun s ↦ (3 / 2 : ℝ) * ((1 + s) ^ α * ‖solVelH ι u s‖ ^ 2)) volume τ₀ N :=
      ((((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
        ((hsol.energySolutionClass.2.1.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))).norm.pow 2)).const_mul
        (3 / 2 : ℝ)).intervalIntegrable_of_Icc hτ₀N
    have hint_ω2 : IntervalIntegrable
        (fun s ↦ (2 * M) * ((1 + s) ^ α * ‖g s‖)) volume τ₀ N :=
      intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτ₀N
        (continuousOn_const (c := 2 * M)) hg_norm_w
    have hint_ω3 : IntervalIntegrable
        (fun s ↦ (1 / (4 * K)) * ((1 + s) ^ α * G s)) volume τ₀ N :=
      ((((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
        (hG_w11.continuousOn.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn)))).const_mul (1 / (4 * K))).intervalIntegrable_of_Icc
        hτ₀N
    have hsplit_ω : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ω s =
        (3 / 2 : ℝ) * (∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
          (2 * M) * (∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖g s‖) +
          (1 / (4 * K)) * ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * G s := by
      have hcongr : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ω s =
          ∫ s in τ₀..(N : ℝ),
            (((3 / 2 : ℝ) * ((1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
              (2 * M) * ((1 + s) ^ α * ‖g s‖)) +
              (1 / (4 * K)) * ((1 + s) ^ α * G s)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ω]; ring
      rw [hcongr, intervalIntegral.integral_add (hint_ω1.add hint_ω2) hint_ω3,
        intervalIntegral.integral_add hint_ω1 hint_ω2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hdiss_le : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 ≤ I_diss := by
      rw [intervalIntegral.integral_of_le hτ₀N]
      exact setIntegral_mono_set hdiss
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
    have hg1_le : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖g s‖ ≤ I_g1 := by
      rw [intervalIntegral.integral_of_le hτ₀N]
      exact setIntegral_mono_set hg_norm_w
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
    have hg2_le : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * G s ≤ (2 / (α + 1)) * I_g2 :=
      intervalIntegral_rpow_mul_tail_le hγ.alpha_nonneg hτ₀_nn hτ₀N hg2_α hg2
        (fun _ _ ↦ sq_nonneg _)
    have h4K_nn : 0 ≤ 1 / (4 * K) := by have := hγ.K_pos; positivity
    rw [hsplit_ω]
    gcongr
  obtain ⟨h_lim, hH_lim_raw⟩ := tendsto_norm_embed_of_cauchy_tail hl_sq hκ_int hκ_nn
    fun t τ ht htτ ↦ by simpa only [map_sub] using hest t τ ht htτ
  have h_eq : h_lim = ι u_inf := strong_embed_eq_of_weak_tendsto hw hH_lim_raw
  have hH_lim : Tendsto (fun t ↦ ι (u t)) atTop (𝓝 (ι u_inf)) := h_eq ▸ hH_lim_raw
  exact ⟨u_inf, hu_inf, tendsto_of_tendsto_embed_of_tendsto_potential hA hF hu_inf hH_lim hΦ_lim⟩

end Theorem3

/-! ### 3. Theorem 1.4 (Strong Convergence with Nonempty Interior) -/

section Theorem4

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma opNorm_fderiv_potential_le_of_ball_subset
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) {x_star : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x_star r ⊆ argMinSet (potential A F)) (x : V) :
    ‖A x + f x‖ ≤ (2 / r) * (A x + f x) (x - x_star) := by
  have hx_star_mem : x_star ∈ argMinSet (potential A F) :=
    hball (Metric.mem_ball_self hr)
  have hstat_xstar : A x_star + f x_star = 0 := by
    rw [argMinSet_potential_eq_stationary hAsymm hAnonneg hF] at hx_star_mem
    exact hx_star_mem
  have hpos_pair : 0 ≤ (A x + f x) (x - x_star) := by
    have hm := fderiv_potential_mono hAsymm hAnonneg hF x x_star
    simpa only [hstat_xstar, sub_zero] using hm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h_eval : ∀ w : V, ‖w‖ ≤ 1 → (A x + f x) w ≤ (2 / r) * (A x + f x) (x - x_star) := by
    intro w hw
    let y : V := x_star + (r / 2) • w
    have hy_mem : y ∈ Metric.ball x_star r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      nlinarith
    have hy_min : y ∈ argMinSet (potential A F) := hball hy_mem
    have hstat_y : A y + f y = 0 := by
      rw [argMinSet_potential_eq_stationary hAsymm hAnonneg hF] at hy_min
      exact hy_min
    have hm := fderiv_potential_mono hAsymm hAnonneg hF x y
    simp only [hstat_y, sub_zero] at hm
    have hxy : x - y = (x - x_star) - (r / 2) • w := by dsimp only [y]; abel
    rw [hxy, map_sub, map_smul, smul_eq_mul] at hm
    have hmul : (r / 2) * (A x + f x) w ≤ (A x + f x) (x - x_star) := by linarith
    calc (A x + f x) w = (2 / r) * ((r / 2) * (A x + f x) w) := by
          field_simp [hr.ne']
      _ ≤ (2 / r) * (A x + f x) (x - x_star) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have h1 : (A x + f x) v ≤ (2 / r) * (A x + f x) (x - x_star) * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp only [map_zero, norm_zero, mul_zero, le_refl]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hw_norm : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hstep := h_eval (‖v‖⁻¹ • v) hw_norm
      rw [map_smul, smul_eq_mul] at hstep
      calc (A x + f x) v = ‖v‖ * (‖v‖⁻¹ * (A x + f x) v) := by
            rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
        _ ≤ ‖v‖ * ((2 / r) * (A x + f x) (x - x_star)) :=
            mul_le_mul_of_nonneg_left hstep hv_pos.le
        _ = (2 / r) * (A x + f x) (x - x_star) * ‖v‖ := by ring
  have h2 : -(A x + f x) v ≤ (2 / r) * (A x + f x) (x - x_star) * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp only [map_zero, neg_zero, norm_zero, mul_zero, le_refl]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hw_norm : ‖‖v‖⁻¹ • (-v)‖ ≤ 1 := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hstep := h_eval (‖v‖⁻¹ • (-v)) hw_norm
      rw [map_smul, map_neg, smul_eq_mul, mul_neg] at hstep
      have hdiv : -(A x + f x) v / ‖v‖ ≤ (2 / r) * (A x + f x) (x - x_star) := by
        simpa only [div_eq_inv_mul, mul_neg] using hstep
      exact (div_le_iff₀ hv_pos).mp hdiv
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma integrableOn_rpow_mul_grad_potential
    {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ} {K t0 α MH : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖g t‖) (Ici 0))
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0))
    (hE_decay : Tendsto (fun t ↦ (1 + t) ^ (2 * α) * energyFn ι A F u t) atTop (𝓝 0))
    (hMH : ∀ t ≥ 0, ‖ι (u t)‖ ≤ MH)
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'')
    {x_star : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x_star r ⊆ argMinSet (potential A F)) :
    IntegrableOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Ici 0) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have hne : (argMinSet (potential A F)).Nonempty := ⟨x_star, hball (Metric.mem_ball_self hr)⟩
  let M : ℝ := max MH 0 + ‖ι x_star‖
  have hM_nn : 0 ≤ M := add_nonneg (le_max_right _ _) (norm_nonneg _)
  have hsub_M : ∀ t ≥ 0, ‖ι (u t - x_star)‖ ≤ M := fun t ht ↦ by
    rw [map_sub]
    calc ‖ι (u t) - ι x_star‖ ≤ ‖ι (u t)‖ + ‖ι x_star‖ := norm_sub_le _ _
      _ ≤ max MH 0 + ‖ι x_star‖ := by gcongr; exact (hMH t ht).trans (le_max_left _ _)
  let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - x_star)‖ ^ 2
  let p' : ℝ → ℝ := fun t ↦ ⟪solVelH ι u t, ι (u t - x_star)⟫_ℝ
  have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq x_star
  have hp'_w11 := hsol.energySolutionClass.isLocallyW11On_inner_vel_sub x_star
  have hp_bd : ∀ t ≥ 0, p t ≤ (1 / 2 : ℝ) * M ^ 2 := fun t ht ↦ by
    dsimp only [p]; gcongr; exact hsub_M t ht
  have hE_bdd : ∃ ME : ℝ, 0 ≤ ME ∧ ∀ t ≥ 0, (1 + t) ^ (2 * α) * energyFn ι A F u t ≤ ME := by
    obtain ⟨T, hT⟩ :=
      eventually_atTop.mp (hE_decay.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)))
    have hE_cont := hsol.energySolutionClass.continuousOn_energyFn (A := A) hF.contDiff
    have hcont : ContinuousOn (fun t ↦ (1 + t) ^ (2 * α) * energyFn ι A F u t) (Icc 0 (max T 0)) :=
      ((continuousOn_one_add_rpow (2 * α) le_rfl).mono Icc_subset_Ici_self).mul
        (hE_cont.mono Icc_subset_Ici_self)
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max (max M0 1) 0, le_max_right _ _, fun t ht ↦ ?_⟩
    rcases le_or_gt t (max T 0) with hle | hgt
    · have hnn : 0 ≤ (1 + t) ^ (2 * α) * energyFn ι A F u t :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (energyFn_nonneg hne u t)
      have hb := hM0 t ⟨ht, hle⟩
      rw [Real.norm_of_nonneg hnn] at hb
      exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hT t ((le_max_left T 0).trans hgt.le)).le.trans
        ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨ME, _, hME⟩ := hE_bdd
  let Mp' : ℝ := Real.sqrt (2 * ME) * M
  have hp'_bd : ∀ t ≥ 0, (1 + t) ^ α * |p' t| ≤ Mp' := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have hpow_sq : ((1 + t) ^ α) ^ 2 = (1 + t) ^ (2 * α) := by
      rw [← Real.rpow_natCast ((1 + t) ^ α) 2, ← Real.rpow_mul h1t.le]; congr 1; ring
    have hvel_le : (1 + t) ^ α * ‖solVelH ι u t‖ ≤ Real.sqrt (2 * ME) := by
      have h1 : ‖solVelH ι u t‖ ^ 2 ≤ 2 * energyFn ι A F u t := by
        rw [energyFn_apply]; linarith [sub_nonneg.mpr (energyStar_le_potential hne (u t))]
      have hsq : ((1 + t) ^ α * ‖solVelH ι u t‖) ^ 2 ≤ 2 * ME := by
        calc ((1 + t) ^ α * ‖solVelH ι u t‖) ^ 2
            = (1 + t) ^ (2 * α) * ‖solVelH ι u t‖ ^ 2 := by rw [mul_pow, hpow_sq]
          _ ≤ (1 + t) ^ (2 * α) * (2 * energyFn ι A F u t) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h1t.le _)
          _ = 2 * ((1 + t) ^ (2 * α) * energyFn ι A F u t) := by ring
          _ ≤ 2 * ME := mul_le_mul_of_nonneg_left (hME t ht) (by norm_num)
      simpa only [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg h1t.le _) (norm_nonneg _))] using
        Real.sqrt_le_sqrt hsq
    have hp'_abs : |p' t| ≤ ‖solVelH ι u t‖ * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hsub_M t ht) (norm_nonneg _))
    calc (1 + t) ^ α * |p' t|
        ≤ (1 + t) ^ α * (‖solVelH ι u t‖ * M) :=
            mul_le_mul_of_nonneg_left hp'_abs (Real.rpow_nonneg h1t.le _)
      _ = ((1 + t) ^ α * ‖solVelH ι u t‖) * M := by ring
      _ ≤ Real.sqrt (2 * ME) * M := mul_le_mul_of_nonneg_right hvel_le hM_nn
  let lam : ℝ → ℝ := fun t ↦ (1 + t) ^ α
  let lam' : ℝ → ℝ := fun t ↦ α * (1 + t) ^ (α - 1)
  let lam'' : ℝ → ℝ := fun t ↦ α * (α - 1) * (1 + t) ^ (α - 2)
  have hlam_w11 : IsLocallyW11On lam lam' := isLocallyW11On_one_add_rpow α
  have hlam'_w11 : IsLocallyW11On lam' lam'' := by
    simpa only [show (α - 1 - 1 : ℝ) = α - 2 by ring] using
      isLocallyW11On_const_mul_one_add_rpow α (α - 1)
  have hlamγ_w11 := hγ.isLocallyW11On_rpow_mul
  have ht0_nn : 0 ≤ t0 := hγ.t0_nonneg
  let I_σ : ℝ := (∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
    M * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖
  let C_bd : ℝ := lam t0 * p' t0 - lam' t0 * p t0 + lam t0 * γ t0 * p t0 +
    Mp' + α * ((1 / 2 : ℝ) * M ^ 2) +
    (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2)) * ((1 + t0) ^ (α - 1) / (1 - α)) + I_σ
  have hgrad_tail : ∀ τ ≥ t0,
      (r / 2) * ∫ t in t0..τ, (1 + t) ^ α * ‖A (u t) + f (u t)‖ ≤ C_bd := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := ht0_nn.trans hτ
    have hae_grad : ∀ᵐ t ∂volume.restrict (Icc t0 τ),
        (r / 2) * (lam t * ‖A (u t) + f (u t)‖) ≤
          -(lam t * deriv p' t) - (lam t * γ t) * p' t +
            lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hae_deriv := ae_restrict_of_ae_restrict_of_subset
        (show Ioc t0 τ ⊆ Ioi 0 from fun _ ht ↦ lt_of_le_of_lt ht0_nn ht.1) hp'_w11.ae_deriv_eq
      have hae_sol := ae_restrict_of_ae_restrict_of_subset
        (show Ioc t0 τ ⊆ Ioi 0 from fun _ ht ↦ lt_of_le_of_lt ht0_nn ht.1) hsol.ae_eq
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_deriv, hae_sol] with t ht hdt hsol_t
      have ht_nn : 0 ≤ t := ht0_nn.trans ht.1.le
      have hlam_nn : 0 ≤ lam t := Real.rpow_nonneg (by linarith) _
      have hgrad_op := opNorm_fderiv_potential_le_of_ball_subset hA.symm hA.nonneg hF hr hball (u t)
      have hgrad_le : (r / 2) * ‖A (u t) + f (u t)‖ ≤ (A (u t) + f (u t)) (u t - x_star) := by
        have h := mul_le_mul_of_nonneg_left hgrad_op (by positivity : 0 ≤ r / 2)
        have heq : (r / 2) * (2 / r) = 1 := by field_simp [hr.ne']
        rwa [← mul_assoc, heq, one_mul] at h
      have heval := DFunLike.congr_fun hsol_t (u t - x_star)
      simp only [add_apply, ι.gelfandDual_apply, inner_add_left, inner_smul_left,
        starRingEnd_apply, star_trivial] at heval
      have hcs : ⟪g t, ι (u t - x_star)⟫_ℝ ≤ M * ‖g t‖ :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hsub_M t ht_nn) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h_inner_id : (A (u t) + f (u t)) (u t - x_star) ≤
          -deriv p' t - γ t * p' t + (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) := by
        rw [add_apply]
        dsimp only [p']
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hgrad_le.trans h_inner_id) hlam_nn
      linarith
    have hgrad_cont : ContinuousOn (fun t ↦ (r / 2) * (lam t * ‖A (u t) + f (u t)‖))
        (Icc t0 τ) :=
      continuousOn_const.mul (((continuousOn_one_add_rpow α ht0_nn).mono Icc_subset_Ici_self).mul
        (((A.continuous.add hF.continuous).comp_continuousOn
          (hsol.energySolutionClass.1.continuousOn.mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn)))).norm))
    have hsub_t0τ : Icc t0 τ ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn)
    have hlam_sub : ContinuousOn lam (Icc t0 τ) :=
      (continuousOn_one_add_rpow α ht0_nn).mono Icc_subset_Ici_self
    have hp_sub : ContinuousOn p (Icc t0 τ) := hp_w11.continuousOn.mono hsub_t0τ
    have hp'_sub : ContinuousOn p' (Icc t0 τ) := hp'_w11.continuousOn.mono hsub_t0τ
    have hγ_sub : ContinuousOn γ (Icc t0 τ) := hγ.w11.continuousOn.mono hsub_t0τ
    have h_lam_dp' : IntervalIntegrable (fun t ↦ lam t * deriv p' t) volume t0 τ := by
      have hweak := (hp'_w11.intervalIntegrable ht0_nn hτ_nn).continuousOn_mul
        (uIcc_of_le hτ ▸ hlam_sub)
      refine IntervalIntegrable.congr_ae hweak ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht0_nn hτ] with s hs hmem
      exact (congrArg (lam s * ·) (hs hmem)).symm
    have h_lamγp' : IntervalIntegrable (fun t ↦ (lam t * γ t) * p' t) volume t0 τ :=
      ((hlam_sub.mul hγ_sub).mul hp'_sub).intervalIntegrable_of_Icc hτ
    have h_σ : IntervalIntegrable (fun t ↦ lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖))
        volume t0 τ := by
      have h1 : IntervalIntegrable (fun t ↦ lam t * ‖solVelH ι u t‖ ^ 2) volume t0 τ :=
        (hlam_sub.mul ((hsol.energySolutionClass.2.1.continuousOn.mono hsub_t0τ).norm.pow
          2)).intervalIntegrable_of_Icc hτ
      have h2 : IntervalIntegrable (fun t ↦ M * (lam t * ‖g t‖)) volume t0 τ :=
        intervalIntegrable_continuousOn_mul_integrableOn ht0_nn hτ (continuousOn_const (c := M))
          hg_norm_w
      exact (h1.add h2).congr fun _ _ ↦ by ring
    have hmono := intervalIntegral.integral_mono_ae_restrict hτ
      (hgrad_cont.intervalIntegrable_of_Icc hτ)
      ((h_lam_dp'.neg.sub h_lamγp').add h_σ) hae_grad
    have h_ibp1 : ∫ t in t0..τ, lam t * deriv p' t =
        lam τ * p' τ - lam t0 * p' t0 - (lam' τ * p τ - lam' t0 * p t0) +
          ∫ t in t0..τ, lam'' t * p t := by
      have h1 :=
        (hlam_w11.absolutelyContinuousOnInterval ht0_nn
          hτ).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
          (hp'_w11.absolutelyContinuousOnInterval ht0_nn hτ)
          (ae_restrict_Ioi_of_uIoc hlam_w11.ae_hasDerivAt ht0_nn hτ)
          (ae_restrict_Ioi_of_uIoc hp'_w11.ae_hasDerivAt ht0_nn hτ)
      have h2 :=
        (hlam'_w11.absolutelyContinuousOnInterval ht0_nn
          hτ).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
          (hp_w11.absolutelyContinuousOnInterval ht0_nn hτ)
          (ae_restrict_Ioi_of_uIoc hlam'_w11.ae_hasDerivAt ht0_nn hτ)
          (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht0_nn hτ)
      have hcongr : ∫ t in t0..τ, lam t * deriv p' t =
          ∫ t in t0..τ, lam t * (⟪u'' t, ι (u t - x_star)⟫_ℝ + ‖solVelH ι u t‖ ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht0_nn hτ] with s hs hmem
        rw [hs hmem]
      rw [hcongr, h1, show (∫ t in t0..τ, lam' t * p' t) =
          ∫ t in t0..τ, lam' t * ⟪solVelH ι u t, ι (u t - x_star)⟫_ℝ from rfl, h2]
      ring
    have h_ibp2 : ∫ t in t0..τ, (lam t * γ t) * p' t =
        lam τ * γ τ * p τ - lam t0 * γ t0 * p t0 -
          ∫ t in t0..τ, (α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) * p t :=
      (hlamγ_w11.absolutelyContinuousOnInterval ht0_nn
        hτ).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        (hp_w11.absolutelyContinuousOnInterval ht0_nn hτ)
        (ae_restrict_Ioi_of_uIoc hlamγ_w11.ae_hasDerivAt ht0_nn hτ)
        (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht0_nn hτ)
    have h_lamγ_nonneg_int :
        ∫ t in t0..τ, (α * (1 + t) ^ (α - 1) * γ t + (1 + t) ^ α * γ' t) * p t ≤ 0 := by
      rw [intervalIntegral.integral_of_le hτ]
      refine integral_nonpos_of_ae ?_
      have hae_γ := ae_restrict_of_ae_restrict_of_subset (fun _ (h : _ ∈ Ioc t0 τ) ↦ h.1)
        hγ.ae_deriv_formula
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_γ] with t _ hγt
      exact mul_nonpos_of_nonpos_of_nonneg hγt (mul_nonneg (by positivity) (sq_nonneg _))
    have h_lam''_le : -∫ t in t0..τ, lam'' t * p t ≤
        (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2)) * ((1 + t0) ^ (α - 1) / (1 - α)) := by
      have hneg_eq : -∫ t in t0..τ, lam'' t * p t =
          ∫ t in t0..τ, (α * (1 - α) * (1 + t) ^ (α - 2)) * p t := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [lam'']; ring
      rw [hneg_eq]
      have hint_L : IntervalIntegrable (fun t ↦ (α * (1 - α) * (1 + t) ^ (α - 2)) * p t)
          volume t0 τ :=
        ((((continuousOn_one_add_rpow (α - 2) ht0_nn).mono Icc_subset_Ici_self).const_mul
          (α * (1 - α))).mul hp_sub).intervalIntegrable_of_Icc hτ
      have hint_R : IntervalIntegrable
          (fun t ↦ (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2)) * (1 + t) ^ (α - 2)) volume t0 τ :=
        (((continuousOn_one_add_rpow (α - 2) ht0_nn).mono Icc_subset_Ici_self).const_mul
          (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2))).intervalIntegrable_of_Icc hτ
      have h1 : ∫ t in t0..τ, (α * (1 - α) * (1 + t) ^ (α - 2)) * p t ≤
          ∫ t in t0..τ, (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2)) * (1 + t) ^ (α - 2) := by
        refine intervalIntegral.integral_mono_on hτ hint_L hint_R fun t ht ↦ ?_
        have hcoef_nn : 0 ≤ α * (1 - α) * (1 + t) ^ (α - 2) :=
          mul_nonneg (mul_nonneg hγ.alpha_nonneg (sub_nonneg.mpr hγ.alpha_lt_one.le))
            (Real.rpow_nonneg (by linarith [ht0_nn, ht.1]) _)
        calc (α * (1 - α) * (1 + t) ^ (α - 2)) * p t
            ≤ (α * (1 - α) * (1 + t) ^ (α - 2)) * ((1 / 2 : ℝ) * M ^ 2) :=
              mul_le_mul_of_nonneg_left (hp_bd t (ht0_nn.trans ht.1)) hcoef_nn
          _ = (α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2)) * (1 + t) ^ (α - 2) := by ring
      have h2 : ∫ t in t0..τ, (1 + t) ^ (α - 2) ≤ (1 + t0) ^ (α - 1) / (1 - α) := by
        have h1α_pos : 0 < 1 - α := sub_pos.mpr hγ.alpha_lt_one
        have hftc : ∫ t in t0..τ, (1 + t) ^ (α - 2) =
            (1 + τ) ^ (α - 1) / (α - 1) - (1 + t0) ^ (α - 1) / (α - 1) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s ↦ (1 + s) ^ (α - 1) / (α - 1)) (fun s hs ↦ ?_)
            (((continuousOn_one_add_rpow (α - 2) ht0_nn).mono
              Icc_subset_Ici_self).intervalIntegrable_of_Icc hτ)
          rw [uIcc_of_le hτ] at hs
          have h1s : 0 < 1 + s := by linarith [ht0_nn, hs.1]
          have hd := (((hasDerivAt_id' s).const_add 1).rpow_const (p := α - 1)
            (Or.inl h1s.ne')).div_const (α - 1)
          refine hd.congr_deriv ?_
          have hne_den : α - 1 ≠ 0 := by linarith [hγ.alpha_lt_one]
          rw [one_mul, mul_div_cancel_left₀ _ hne_den, show α - 1 - 1 = α - 2 by ring]
        rw [hftc]
        have hτ_nn' : 0 ≤ (1 + τ) ^ (α - 1) := Real.rpow_nonneg (by linarith) _
        have hsub_eq : (1 + τ) ^ (α - 1) / (α - 1) - (1 + t0) ^ (α - 1) / (α - 1) =
            ((1 + t0) ^ (α - 1) - (1 + τ) ^ (α - 1)) / (1 - α) := by
          field_simp [show α - 1 ≠ 0 by linarith, h1α_pos.ne']; ring
        rw [hsub_eq]
        exact div_le_div_of_nonneg_right (by linarith) h1α_pos.le
      rw [intervalIntegral.integral_const_mul] at h1
      have hcoef_nn : 0 ≤ α * (1 - α) * ((1 / 2 : ℝ) * M ^ 2) :=
        mul_nonneg (mul_nonneg hγ.alpha_nonneg (sub_nonneg.mpr hγ.alpha_lt_one.le)) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hcoef_nn)
    have h_σ_le : ∫ t in t0..τ, lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) ≤ I_σ := by
      have h1 : IntervalIntegrable (fun t ↦ lam t * ‖solVelH ι u t‖ ^ 2) volume t0 τ :=
        (hlam_sub.mul ((hsol.energySolutionClass.2.1.continuousOn.mono hsub_t0τ).norm.pow
          2)).intervalIntegrable_of_Icc hτ
      have h2 : IntervalIntegrable (fun t ↦ M * (lam t * ‖g t‖)) volume t0 τ :=
        intervalIntegrable_continuousOn_mul_integrableOn ht0_nn hτ (continuousOn_const (c := M))
          hg_norm_w
      have hcongr : ∫ t in t0..τ, lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) =
          (∫ t in t0..τ, lam t * ‖solVelH ι u t‖ ^ 2) + M * ∫ t in t0..τ, lam t * ‖g t‖ := by
        have h0 : ∫ t in t0..τ, lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) =
            ∫ t in t0..τ, (lam t * ‖solVelH ι u t‖ ^ 2 + M * (lam t * ‖g t‖)) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [h0, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
      have ha : ∫ t in t0..τ, lam t * ‖solVelH ι u t‖ ^ 2 ≤
          ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hτ]
        exact setIntegral_mono_set hdiss
          ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _))
          (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ht0_nn))).eventuallySubset
      have hb : ∫ t in t0..τ, lam t * ‖g t‖ ≤ ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖ := by
        rw [intervalIntegral.integral_of_le hτ]
        exact setIntegral_mono_set hg_norm_w
          ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
          (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ht0_nn))).eventuallySubset
      rw [hcongr]
      exact add_le_add ha (mul_le_mul_of_nonneg_left hb hM_nn)
    have h_bd_1 : -(lam τ * p' τ) ≤ Mp' :=
      (neg_le_abs _).trans (by
        dsimp only [lam]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) α)]
        exact hp'_bd τ hτ_nn)
    have h_bd_2 : lam' τ * p τ ≤ α * ((1 / 2 : ℝ) * M ^ 2) := by
      have hpow_le : (1 + τ) ^ (α - 1) ≤ 1 := by
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by linarith), inv_le_one_iff₀]
        right; exact Real.one_le_rpow (by linarith) (sub_nonneg.mpr hγ.alpha_lt_one.le)
      have hlam'_le : lam' τ ≤ α := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_le hγ.alpha_nonneg
      calc lam' τ * p τ ≤ α * p τ :=
            mul_le_mul_of_nonneg_right hlam'_le (mul_nonneg (by positivity) (sq_nonneg _))
        _ ≤ α * ((1 / 2 : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_left (hp_bd τ hτ_nn) hγ.alpha_nonneg
    have h_bd_3 : 0 ≤ lam τ * γ τ * p τ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hγ.nonneg hτ_nn))
        (mul_nonneg (by positivity) (sq_nonneg _))
    have hsplit_rhs : ∫ t in t0..τ, (-(lam t * deriv p' t) - (lam t * γ t) * p' t +
          lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖)) =
        -(∫ t in t0..τ, lam t * deriv p' t) - (∫ t in t0..τ, (lam t * γ t) * p' t) +
          ∫ t in t0..τ, lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖) := by
      have h_neg_lam_dp' : IntervalIntegrable (fun t ↦ -(lam t * deriv p' t)) volume t0 τ :=
        h_lam_dp'.neg
      have hcongr_neg : ∫ t in t0..τ, -(lam t * deriv p' t) =
          -∫ t in t0..τ, lam t * deriv p' t := intervalIntegral.integral_neg
      rw [intervalIntegral.integral_add (h_neg_lam_dp'.sub h_lamγp') h_σ,
        intervalIntegral.integral_sub h_neg_lam_dp' h_lamγp', hcongr_neg]
    have hmono' : (r / 2) * ∫ t in t0..τ, lam t * ‖A (u t) + f (u t)‖ ≤
        ∫ t in t0..τ, (-(lam t * deriv p' t) - (lam t * γ t) * p' t +
          lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖)) := by
      have h_eq : (∫ t in t0..τ, (-fun t ↦ lam t * deriv p' t) t - (lam t * γ t) * p' t +
            lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖)) =
          ∫ t in t0..τ, (-(lam t * deriv p' t) - (lam t * γ t) * p' t +
            lam t * (‖solVelH ι u t‖ ^ 2 + M * ‖g t‖)) := rfl
      simpa only [intervalIntegral.integral_const_mul, h_eq] using hmono
    rw [hsplit_rhs, h_ibp1, h_ibp2] at hmono'
    dsimp only [C_bd]
    linarith
  have hcont_t0 : ContinuousOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Icc 0 t0) :=
    ((continuousOn_one_add_rpow α le_rfl).mono Icc_subset_Ici_self).mul
      (((A.continuous.add hF.continuous).comp_continuousOn
        (hsol.energySolutionClass.1.continuousOn.mono Icc_subset_Ici_self)).norm)
  have hint_t0 : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Icc 0 t0) :=
    hcont_t0.integrableOn_Icc
  have hint_Ioi : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Ioi t0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C_bd / (r / 2)) t0 (fun N : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop ?_
    · have hc : ContinuousOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Icc t0 (max t0 N)) :=
        ((continuousOn_one_add_rpow α ht0_nn).mono Icc_subset_Ici_self).mul
          (((A.continuous.add hF.continuous).comp_continuousOn
            (hsol.energySolutionClass.1.continuousOn.mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn)))).norm)
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
        (Ioc_subset_Ioc_right (le_max_right _ _))
    · filter_upwards [eventually_ge_atTop (Nat.ceil t0)] with N hN
      have ht0N : t0 ≤ (N : ℝ) := (Nat.le_ceil t0).trans (by exact_mod_cast hN)
      have hnorm_eq : ∫ t in t0..(N : ℝ), ‖(1 + t) ^ α * ‖A (u t) + f (u t)‖‖ =
          ∫ t in t0..(N : ℝ), (1 + t) ^ α * ‖A (u t) + f (u t)‖ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le ht0N] at ht
        exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht0_nn, ht.1]) _)
          (norm_nonneg _))
      rw [hnorm_eq]
      exact (le_div_iff₀' (by positivity : 0 < r / 2)).mpr (hgrad_tail N ht0N)
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 t0 ∪ Ioi t0 := fun t ht ↦ by
    rcases le_or_gt t t0 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  exact (hint_t0.union hint_Ioi).mono_set hunion

private lemma integrableOn_gelfandDual_solVelH
    {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hF : IsConvexPotential f F)
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖g t‖) (Ici 0))
    (hg_l1_0 : IntegrableOn g (Ici 0))
    (hgrad_int : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IntegrableOn (fun t ↦ ι.gelfandDual (solVelH ι u t)) (Ici 0) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  let v : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (solVelH ι u t)
  let v' : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (u'' t)
  let ψ : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (g t) - (A (u t) + f (u t))
  have hv_w11 : IsLocallyW11On v v' := hsol.energySolutionClass.2.1.comp_clm ι.gelfandDual
  obtain ⟨τ₀, hτ₀_t0, hkernel⟩ := dampedKernel_integrableOn hγ
  have hτ₀_nn : 0 ≤ τ₀ := hγ.t0_nonneg.trans hτ₀_t0
  have hψ_loc : LocallyIntegrableOn ψ (Ici τ₀) := by
    have h1 : LocallyIntegrableOn (fun t ↦ ι.gelfandDual (g t)) (Ici τ₀) :=
      (IntegrableOn.mono_set (ι.gelfandDual.integrable_comp hg_l1_0)
        (Ici_subset_Ici.mpr hτ₀_nn)).locallyIntegrableOn
    have h2 : LocallyIntegrableOn (fun t ↦ A (u t) + f (u t)) (Ici τ₀) :=
      ((A.continuous.add hF.continuous).comp_continuousOn
        (hsol.energySolutionClass.1.continuousOn.mono
          (Ici_subset_Ici.mpr hτ₀_nn))).locallyIntegrableOn measurableSet_Ici
    exact h1.sub h2
  have hae_ode : ∀ᵐ t ∂volume.restrict (Ioi τ₀), v' t + γ t • v t = ψ t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ₀_nn) hsol.ae_eq]
      with t hsol_t
    dsimp only [v, v', ψ]
    rw [← map_smul, ← map_add]
    exact eq_sub_of_add_eq hsol_t
  have hv_le : ∀ t ≥ τ₀, ‖v t‖ ≤ Real.exp (-∫ s in τ₀..t, γ s) * ‖v τ₀‖ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖ := fun t ht ↦
    ODE.norm_damped_deriv_le_of_ac_banach
      (hγ.w11.continuousOn.mono (Ici_subset_Ici.mpr hτ₀_nn))
      (fun b hb ↦ hv_w11.absolutelyContinuousOnInterval hτ₀_nn hb.le)
      (fun b hb ↦ ae_restrict_Ioi_of_uIoc hv_w11.ae_hasDerivAt hτ₀_nn hb.le)
      hψ_loc hae_ode ht
  have hκ_int : IntegrableOn (fun t ↦ Real.exp (-∫ s in τ₀..t, γ s) * ‖v τ₀‖ +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ‖ψ s‖) (Ioi τ₀) := by
    refine integrableOn_damped_variation_of_rpow_bound hγ hτ₀_t0
      (fun τ hτ R hR ↦ (hkernel τ hτ).2.1 R hR) (norm_nonneg _)
      (fun _ _ ↦ norm_nonneg _) hψ_loc.norm
      (B_ψ := ‖ι‖ * (∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖) +
        ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖A (u s) + f (u s)‖)
      fun N hτ₀N ↦ ?_
    have hψ_icc : IntegrableOn (fun s ↦ ‖ψ s‖) (Icc τ₀ N) :=
      Integrable.norm (hψ_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc)
    have hint_L : IntervalIntegrable (fun s ↦ (1 + s) ^ α * ‖ψ s‖) volume τ₀ N :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀N).mpr
        (hψ_icc.continuousOn_mul ((continuousOn_one_add_rpow α hτ₀_nn).mono
          Icc_subset_Ici_self) isCompact_Icc)
    have hint_R1 : IntervalIntegrable (fun s ↦ ‖ι‖ * ((1 + s) ^ α * ‖g s‖)) volume τ₀ N :=
      intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτ₀N
        (continuousOn_const (c := ‖ι‖)) hg_norm_w
    have hint_R2 : IntervalIntegrable (fun s ↦ (1 + s) ^ α * ‖A (u s) + f (u s)‖)
        volume τ₀ N := by
      simpa only [one_mul] using intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτ₀N
        (continuousOn_const (c := (1 : ℝ))) hgrad_int
    have h1 : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖ψ s‖ ≤
        (∫ s in τ₀..(N : ℝ), ‖ι‖ * ((1 + s) ^ α * ‖g s‖)) +
          ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖A (u s) + f (u s)‖ := by
      rw [← intervalIntegral.integral_add hint_R1 hint_R2]
      refine intervalIntegral.integral_mono_on hτ₀N hint_L (hint_R1.add hint_R2) fun s hs ↦ ?_
      have hpow_nn : 0 ≤ (1 + s) ^ α := Real.rpow_nonneg (by linarith [hτ₀_nn, hs.1]) _
      have htri : ‖ψ s‖ ≤ ‖ι‖ * ‖g s‖ + ‖A (u s) + f (u s)‖ := by
        calc ‖ψ s‖ = ‖ι.gelfandDual (g s) - (A (u s) + f (u s))‖ := rfl
          _ ≤ ‖ι.gelfandDual (g s)‖ + ‖A (u s) + f (u s)‖ := norm_sub_le _ _
          _ ≤ ‖ι.gelfandDual‖ * ‖g s‖ + ‖A (u s) + f (u s)‖ := by
              gcongr; exact ι.gelfandDual.le_opNorm _
          _ = ‖ι‖ * ‖g s‖ + ‖A (u s) + f (u s)‖ := by rw [ι.norm_gelfandDual]
      calc (1 + s) ^ α * ‖ψ s‖ ≤ (1 + s) ^ α * (‖ι‖ * ‖g s‖ + ‖A (u s) + f (u s)‖) :=
            mul_le_mul_of_nonneg_left htri hpow_nn
        _ = ‖ι‖ * ((1 + s) ^ α * ‖g s‖) + (1 + s) ^ α * ‖A (u s) + f (u s)‖ := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have ha : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖g s‖ ≤
        ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖ := by
      rw [intervalIntegral.integral_of_le hτ₀N]
      exact setIntegral_mono_set hg_norm_w
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
    have hb : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖A (u s) + f (u s)‖ ≤
        ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖A (u s) + f (u s)‖ := by
      rw [intervalIntegral.integral_of_le hτ₀N]
      exact setIntegral_mono_set hgrad_int
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg ι)) hb)
  have hint_tail : IntegrableOn v (Ioi τ₀) := by
    refine Integrable.mono' hκ_int ((hv_w11.continuousOn.mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hv_le t (mem_Ioi.mp ht).le
  have hint_0τ₀ : IntegrableOn v (Icc 0 τ₀) :=
    (hv_w11.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 τ₀ ∪ Ioi τ₀ := fun t ht ↦ by
    rcases le_or_gt t τ₀ with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  exact (hint_0τ₀.union hint_tail).mono_set hunion

/-- Strong convergence in `V` under nonempty interior of equilibria: let `u` satisfy
`IsDampedHyperbolicSol` with `ι : V →L[ℝ] H` injective. Assume
`interior (argMinSet (potential A F))` is nonempty, `(1 + t)^α • g ∈ L¹([0, ∞); H)`, and
`ι ∘ u` is bounded in `H` on `[0, ∞)`. Then there exists `u_inf ∈ argMinSet (potential A F)`
such that `u(t) → u_inf` strongly in `V` as `t → ∞`. -/
theorem tendsto_of_nonempty_interior_argMinSet
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hint_ne : (interior (argMinSet (potential A F))).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hH_bdd : ∃ MH : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ MH)
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∃ u_inf ∈ argMinSet (potential A F), Tendsto u atTop (𝓝 u_inf) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  obtain ⟨x_star, hx_star⟩ := hint_ne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_star)
  have hne : (argMinSet (potential A F)).Nonempty := ⟨x_star, hball (Metric.mem_ball_self hr)⟩
  obtain ⟨MH, hMH⟩ := hH_bdd
  obtain ⟨hg_norm_w, hg_l1_0⟩ := integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg
  have h2α_nn : 0 ≤ 2 * α := by linarith [hγ.alpha_nonneg]
  have h2α_lt : 2 * α < 1 + α := by linarith [hγ.alpha_lt_one]
  have hg' : IntegrableOn (fun t ↦ (1 + t) ^ (2 * α / 2) • g t) (Ici 0) := by
    simpa only [show (2 : ℝ) * α / 2 = α by ring] using hg
  obtain ⟨hdiss_raw, hE_decay, _⟩ :=
    energy_decay_and_dissipation hγ hA hF hne h2α_nn h2α_lt hg' (Or.inl ⟨MH, hMH⟩) hsol
  have hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
    simpa only [two_mul, add_sub_cancel_right] using hdiss_raw
  have hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))) :=
    tendsto_potential_of_tendsto_rpow_energyFn hne h2α_nn hE_decay
  obtain ⟨⟨MV, hMV⟩, _⟩ := bddAbove_norm_embed_of_dissipation hγ hA hF hne hg hdiss hΦ_lim hsol
  obtain ⟨u_inf, hu_inf, hw⟩ :=
    weak_tendsto_of_dissipation hι hγ hA hF hne hg hdiss hΦ_lim hsol
  have hgrad_int : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖A (u t) + f (u t)‖) (Ici 0) :=
    integrableOn_rpow_mul_grad_potential hγ hA hF hg_norm_w hdiss hE_decay hMH hsol hr hball
  have hv_int : IntegrableOn (fun t ↦ ι.gelfandDual (solVelH ι u t)) (Ici 0) :=
    integrableOn_gelfandDual_solVelH hγ hF hg_norm_w hg_l1_0 hgrad_int hsol
  let w : ℝ → StrongDual ℝ V := fun t ↦ ι.gelfandDual (ι (u t))
  have hw_diff : ∀ t τ : ℝ, 0 ≤ t → t ≤ τ →
      ‖w τ - w t‖ ≤ ∫ s in t..τ, ‖ι.gelfandDual (solVelH ι u s)‖ := by
    intro t τ ht htτ
    have hw_w11 : IsLocallyW11On w (fun s ↦ ι.gelfandDual (ι (u' s))) :=
      hsol.energySolutionClass.1.comp_clm (ι.gelfandDual.comp ι)
    have hftc := hw_w11.integral_eq_sub ht (ht.trans htτ)
    have hcongr : ∫ s in t..τ, ι.gelfandDual (ι (u' s)) =
        ∫ s in t..τ, ι.gelfandDual (solVelH ι u s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_restrict_Ioi_of_uIoc hsol.energySolutionClass.2.2 ht htτ]
        with s hs hmem
      rw [hs hmem]
    rw [← hftc, hcongr]
    exact intervalIntegral.norm_integral_le_integral_norm htτ
  have htail_v : Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, ‖ι.gelfandDual (solVelH ι u s)‖)
      atTop (𝓝 0) := by
    have hv_norm : IntegrableOn (fun s ↦ ‖ι.gelfandDual (solVelH ι u s)‖) (Ici 0) := hv_int.norm
    have heq := (tail_integral_w11 hv_norm).1
    have hprim : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ‖ι.gelfandDual (solVelH ι u s)‖)
        atTop (𝓝 (∫ s in Ioi (0 : ℝ), ‖ι.gelfandDual (solVelH ι u s)‖)) :=
      intervalIntegral_tendsto_integral_Ioi 0 (hv_norm.mono_set Ioi_subset_Ici_self) tendsto_id
    have hsub : Tendsto (fun t : ℝ ↦ (∫ s in Ioi (0 : ℝ), ‖ι.gelfandDual (solVelH ι u s)‖) -
          ∫ s in (0 : ℝ)..t, ‖ι.gelfandDual (solVelH ι u s)‖) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), ‖ι.gelfandDual (solVelH ι u s)‖)).sub hprim
    exact hsub.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (heq t ht).symm)
  have hH_cauchy : CauchySeq (fun t ↦ ι (u t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let MV1 : ℝ := max MV 1
    have hMV1_pos : 0 < MV1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let C : ℝ := (4 * (ε / (4 * MV1)))⁻¹
    have hC_pos : 0 < C := by positivity
    have hP_bd : ∀ v : V, ‖ι v‖ ≤ C * ‖ι.gelfandDual (ι v)‖ + (ε / (4 * MV1)) * ‖v‖ :=
      fun v ↦ ι.norm_le_inv_mul_gelfandDual_add_mul_norm v (by positivity)
    have htail_lt : ∀ᶠ t in atTop,
        ∫ s in Ioi t, ‖ι.gelfandDual (solVelH ι u s)‖ < ε / (2 * C) :=
      htail_v.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * C)))
    obtain ⟨T, hT⟩ := eventually_atTop.mp (htail_lt.and (eventually_ge_atTop (0 : ℝ)))
    refine ⟨T, fun t ht τ hτ ↦ ?_⟩
    wlog htτ : t ≤ τ generalizing t τ
    · rw [dist_comm]
      exact this τ hτ t ht (le_of_not_ge htτ)
    have ht_T := hT t ht
    have h_w_le : ‖w τ - w t‖ ≤ ∫ s in Ioi t, ‖ι.gelfandDual (solVelH ι u s)‖ := by
      refine (hw_diff t τ ht_T.2 htτ).trans ?_
      rw [intervalIntegral.integral_of_le htτ]
      exact setIntegral_mono_set
        (hv_int.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_T.2))).norm
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ norm_nonneg _)
        Ioc_subset_Ioi_self.eventuallySubset
    have h_C_lt : C * ‖ι.gelfandDual (ι (u t - u τ))‖ < ε / 2 := by
      have heq_sub : ι.gelfandDual (ι (u t - u τ)) = -(w τ - w t) := by
        dsimp only [w]; rw [map_sub, map_sub, neg_sub]
      rw [heq_sub, norm_neg]
      calc C * ‖w τ - w t‖ ≤ C * ∫ s in Ioi t, ‖ι.gelfandDual (solVelH ι u s)‖ :=
            mul_le_mul_of_nonneg_left h_w_le hC_pos.le
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left ht_T.1 hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    have h_MV_le : (ε / (4 * MV1)) * ‖u t - u τ‖ ≤ ε / 2 := by
      have htri : ‖u t - u τ‖ ≤ 2 * MV1 := by
        calc ‖u t - u τ‖ ≤ ‖u t‖ + ‖u τ‖ := norm_sub_le _ _
          _ ≤ MV + MV := add_le_add (hMV t ht_T.2) (hMV τ (ht_T.2.trans htτ))
          _ ≤ MV1 + MV1 := add_le_add (le_max_left _ _) (le_max_left _ _)
          _ = 2 * MV1 := by ring
      calc (ε / (4 * MV1)) * ‖u t - u τ‖ ≤ (ε / (4 * MV1)) * (2 * MV1) := by gcongr
        _ = ε / 2 := by field_simp [hMV1_pos.ne']; norm_num
    rw [dist_eq_norm, ← map_sub]
    calc ‖ι (u t - u τ)‖ ≤ C * ‖ι.gelfandDual (ι (u t - u τ))‖ + (ε / (4 * MV1)) * ‖u t - u τ‖ :=
          hP_bd (u t - u τ)
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h_C_lt h_MV_le
      _ = ε := add_halves ε
  obtain ⟨h_lim, hH_lim_raw⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  have h_eq : h_lim = ι u_inf := strong_embed_eq_of_weak_tendsto hw hH_lim_raw
  have hH_lim : Tendsto (fun t ↦ ι (u t)) atTop (𝓝 (ι u_inf)) := h_eq ▸ hH_lim_raw
  exact ⟨u_inf, hu_inf, tendsto_of_tendsto_embed_of_tendsto_potential hA hF hu_inf hH_lim hΦ_lim⟩

end Theorem4

end Papers.arxiv_1608_08760

end
