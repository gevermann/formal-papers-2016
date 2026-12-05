module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Zheng, Lingyang Song, Dusit Niyato,
   Zhu Han, "Resource Allocation in Wireless Powered Relay Networks: A Bargaining Game
   Approach", arXiv:1611.04145 (v1), https://arxiv.org/abs/1611.04145. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_04145.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Energy Transmission: Dedicators, Enjoyers, Time Alignment, and Channel Ordering

Formalizes Section III.B (`Dedicators and Enjoyers for Energy Transmission`) and Appendices A–B of
Zijie Zheng, Lingyang Song, Dusit Niyato, and Zhu Han, *Resource Allocation in Wireless Powered
Relay Networks: A Bargaining Game Approach* (`arXiv:1611.04145v1`), establishing the linear-
fractional monotonicity of the Nash bargaining objective in each source's energy-harvesting
transmit power $P_i^{s1}$, the binary dedicator/enjoyer classification, equality of dedicator
energy-harvesting durations $\alpha_i = \max_j \alpha_j$, and the channel-and-traffic ordering of
dedicators versus enjoyers.

## Main declarations

- `Papers.arxiv_1611_04145.IsDedicator`, `Papers.arxiv_1611_04145.IsEnjoyer`,
  `Papers.arxiv_1611_04145.IsBinaryEnergy`: full-power energy transmission ($P_i^{s1} = P_0^s$),
  zero energy transmission ($P_i^{s1} = 0$), and binary energy-power profile.
- `Papers.arxiv_1611_04145.nashObjective_ps1_monotone_or_antitone`: linear-fractional
  monotonicity and antitonicity of `nashObjective` in $P_i^{s1} \in [0, P_0^s]$.
- `Papers.arxiv_1611_04145.exists_binaryEnergy_dominating` and
  `Papers.arxiv_1611_04145.isBinaryEnergy_of_maximizer`: dominance by binary energy strategies
  and binary energy optimality at global maximizers.
- `Papers.arxiv_1611_04145.exists_equalDedicatorTime_dominating` and
  `Papers.arxiv_1611_04145.dedicator_alpha_eq_max_of_maximizer`: equal energy-harvesting
  duration $\alpha_i = \max_j \alpha_j$ across dedicators.
- `Papers.arxiv_1611_04145.swap_dedicator_nashObjective_ge` and
  `Papers.arxiv_1611_04145.dedicator_order_of_maximizer`: dedicator selection priority under
  $\beta_j P_j^{s0} \le \beta_i P_i^{s0}$ and $|h_j|^2 \le |h_i|^2$.

## Source correspondence

- `arXiv:1611.04145v1`, Section III.B and Appendices A–B: Definitions 1–2, Theorem 1 (Appendix A,
  equations `(19)`–`(20)`), Corollary 1, and Corollary 2 (Appendix B, equations `(21)`–`(22)`).

## Formalization notes

1. In Appendix A (equations `(19)`–`(20)`), the displayed coefficients omit $|h_i|^2$ in $A_5$,
   omit $\sum_k \gamma_k T P^r$ in $A_4$, and contain minor index slips in $A_1, A_3$; the exact
   numerator-denominator determinant is $\alpha_i (\eta T |h_i|^2 P_i^{s0} \beta_i -
   (E_{-i} - \varphi))$. When the slope vanishes or $\alpha_i = 0$, intermediate $P_i^{s1}$ values
   achieve the same objective; `exists_binaryEnergy_dominating` always produces a binary profile
   without loss of optimality and `isBinaryEnergy_of_maximizer` holds under non-zero slope and
   $\alpha_i > 0$. Similarly, Corollary 1 holds unconditionally by dominance
   (`exists_equalDedicatorTime_dominating`) and at maximizers under strictly positive slope
   (`dedicator_alpha_eq_max_of_maximizer`).
2. In Corollary 2, the text writes $|h_1|^2 \ge |h_2|^2$ for $|h_i|^2 \ge |h_j|^2$ and states
   "if and only if", whereas binary $P^{s1} \in \{0, P_0^s\}$ satisfies $P_i^{s1} = P_j^{s1}$
   within each group regardless of strict parameter inequalities; Appendix B (eqs. `(21)`–`(22)`)
   proves the unidirectional swap inequality $\Phi_i \ge \Phi_j$ (strict when $|h_i|^2 > |h_j|^2$
   and $\alpha > 0$), excluding $P_i^{s1} < P_j^{s1}$ at any maximizer. See `README.md`
   (`## Formalization Notes`).
-/

namespace Papers.arxiv_1611_04145

open scoped BigOperators

noncomputable section

public section

/-- Source $s_i$ is a dedicator when it transmits RF energy at maximum power $P_i^{s1} = P_0^s$
(`arXiv:1611.04145v1`, Section III.B). -/
def IsDedicator {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) : Prop :=
  x.ps1 i = p.P₀s

theorem isDedicator_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) (i : Fin N) :
    IsDedicator p x i = (x.ps1 i = p.P₀s) := by unfold IsDedicator; rfl

@[simp]
theorem isDedicator_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} {i : Fin N} :
    IsDedicator p x i ↔ x.ps1 i = p.P₀s := by rw [isDedicator_def]

/-- Source $s_i$ is an enjoyer when it transmits zero RF energy $P_i^{s1} = 0$
(`arXiv:1611.04145v1`, Section III.B). -/
def IsEnjoyer {N : ℕ} (x : Strategy N) (i : Fin N) : Prop :=
  x.ps1 i = 0

theorem isEnjoyer_def {N : ℕ} (x : Strategy N) (i : Fin N) :
    IsEnjoyer x i = (x.ps1 i = 0) := by unfold IsEnjoyer; rfl

@[simp]
theorem isEnjoyer_iff {N : ℕ} {x : Strategy N} {i : Fin N} :
    IsEnjoyer x i ↔ x.ps1 i = 0 := by rw [isEnjoyer_def]

/-- Binary energy-transmission profile in which every source is either a dedicator or an enjoyer
(`arXiv:1611.04145v1`, Section III.B). -/
def IsBinaryEnergy {N : ℕ} (p : NetworkParams N) (x : Strategy N) : Prop :=
  ∀ i, IsDedicator p x i ∨ IsEnjoyer x i

theorem isBinaryEnergy_def {N : ℕ} (p : NetworkParams N) (x : Strategy N) :
    IsBinaryEnergy p x = ∀ i, IsDedicator p x i ∨ IsEnjoyer x i := by unfold IsBinaryEnergy; rfl

@[simp]
theorem isBinaryEnergy_iff {N : ℕ} {p : NetworkParams N} {x : Strategy N} :
    IsBinaryEnergy p x ↔ ∀ i, IsDedicator p x i ∨ IsEnjoyer x i := by rw [isBinaryEnergy_def]

/-- Strategy obtained by replacing `x.ps1 i` with `q` while holding other coordinates fixed. -/
def updatePs1 {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) : Strategy N :=
  { x with ps1 := Function.update x.ps1 i q }

theorem updatePs1_def {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    updatePs1 x i q = { x with ps1 := Function.update x.ps1 i q } := by unfold updatePs1; rfl

@[simp] theorem updatePs1_ps1 {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).ps1 = Function.update x.ps1 i q := by rw [updatePs1_def]
@[simp] theorem updatePs1_ps0 {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).ps0 = x.ps0 := by rw [updatePs1_def]
@[simp] theorem updatePs1_pr {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).pr = x.pr := by rw [updatePs1_def]
@[simp] theorem updatePs1_α {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).α = x.α := by rw [updatePs1_def]
@[simp] theorem updatePs1_β {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).β = x.β := by rw [updatePs1_def]
@[simp] theorem updatePs1_γ {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    (updatePs1 x i q).γ = x.γ := by rw [updatePs1_def]

/-- Internal helper simultaneously updating `x.α i := a` and `x.ps1 i := q`. -/
private def updateAlphaPs1 {N : ℕ} (x : Strategy N) (i : Fin N) (a q : ℝ) : Strategy N :=
  { x with α := Function.update x.α i a, ps1 := Function.update x.ps1 i q }

private lemma updatePs1_eq_updateAlphaPs1 {N : ℕ} (x : Strategy N) (i : Fin N) (q : ℝ) :
    updatePs1 x i q = updateAlphaPs1 x i (x.α i) q := by
  rw [updatePs1_def, updateAlphaPs1]; ext k <;> simp

private lemma updateAlphaPs1_self {N : ℕ} (x : Strategy N) (i : Fin N) :
    updateAlphaPs1 x i (x.α i) (x.ps1 i) = x := by
  rw [updateAlphaPs1]; ext k <;> simp

private lemma harvestedEnergy_updateAlphaPs1 {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) (a q : ℝ) :
    harvestedEnergy p (updateAlphaPs1 x i a q) =
      (harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) +
        p.η * p.T * p.hSq i * (a * q) := by
  rw [harvestedEnergy_def, harvestedEnergy_def,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ (updateAlphaPs1 x i a q).α k *
      (updateAlphaPs1 x i a q).ps1 k * p.hSq k) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ x.α k * x.ps1 k * p.hSq k) (Finset.mem_univ i)]
  have htail : ∑ k ∈ Finset.univ.erase i,
      (updateAlphaPs1 x i a q).α k * (updateAlphaPs1 x i a q).ps1 k * p.hSq k =
      ∑ k ∈ Finset.univ.erase i, x.α k * x.ps1 k * p.hSq k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [updateAlphaPs1, Finset.ne_of_mem_erase hk]
  have hi_α : (updateAlphaPs1 x i a q).α i = a := by simp [updateAlphaPs1]
  have hi_p : (updateAlphaPs1 x i a q).ps1 i = q := by simp [updateAlphaPs1]
  rw [htail, hi_α, hi_p]; ring

private lemma relayUtility_updateAlphaPs1 {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) (a q : ℝ) :
    relayUtility p (updateAlphaPs1 x i a q) =
      p.η * p.T * p.hSq i * (a * q) +
        ((harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) -
          relayEnergyCost p x) := by
  rw [relayUtility_def, harvestedEnergy_updateAlphaPs1, relayEnergyCost_def, relayEnergyCost_def]
  change _ - (p.T * x.pr * ∑ k, x.γ k + p.E₀) = _; ring

private lemma nashObjective_updateAlphaPs1 {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) (a q : ℝ) :
    nashObjective p (updateAlphaPs1 x i a q) =
      ((∏ k ∈ Finset.univ.erase i, sourceUtility p x k) * pairCapacity p x i) *
        ((p.η * p.T * p.hSq i * (a * q) +
          ((harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) -
            relayEnergyCost p x)) /
          (a * q + x.ps0 i * x.β i)) := by
  set y := updateAlphaPs1 x i a q
  rw [nashObjective_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    relayUtility_updateAlphaPs1]
  have htail : ∏ k ∈ Finset.univ.erase i, sourceUtility p y k =
      ∏ k ∈ Finset.univ.erase i, sourceUtility p x k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [sourceUtility_def, sourceUtility_def, pairCapacity_def, pairCapacity_def,
      sourceRate_def, sourceRate_def, relayRate_def, relayRate_def,
      sourceEnergy_def, sourceEnergy_def]
    simp [y, updateAlphaPs1, Finset.ne_of_mem_erase hk]
  have hui : sourceUtility p y i = pairCapacity p x i / (a * q + x.ps0 i * x.β i) := by
    have hcap : pairCapacity p y i = pairCapacity p x i := by
      rw [pairCapacity_def, pairCapacity_def, sourceRate_def, sourceRate_def,
        relayRate_def, relayRate_def]; rfl
    rw [sourceUtility_def, hcap, sourceEnergy_def]
    have hαi : y.α i = a := by simp [y, updateAlphaPs1]
    have hpi : y.ps1 i = q := by simp [y, updateAlphaPs1]
    change pairCapacity p x i / (y.ps1 i * y.α i + x.ps0 i * x.β i) = _
    rw [hαi, hpi]; ring
  rw [htail, hui]; ring

private lemma nashObjective_updateAlphaPs1_sub {N : ℕ} (p : NetworkParams N) (x : Strategy N)
    (i : Fin N) {a₁ q₁ a₂ q₂ : ℝ} (hd₁ : 0 < a₁ * q₁ + x.ps0 i * x.β i)
    (hd₂ : 0 < a₂ * q₂ + x.ps0 i * x.β i) :
    nashObjective p (updateAlphaPs1 x i a₂ q₂) -
        nashObjective p (updateAlphaPs1 x i a₁ q₁) =
      ((∏ k ∈ Finset.univ.erase i, sourceUtility p x k) * pairCapacity p x i) *
        (p.η * p.T * p.hSq i * x.ps0 i * x.β i -
          ((harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) -
            relayEnergyCost p x)) *
        (a₂ * q₂ - a₁ * q₁) /
        ((a₁ * q₁ + x.ps0 i * x.β i) * (a₂ * q₂ + x.ps0 i * x.β i)) := by
  rw [nashObjective_updateAlphaPs1, nashObjective_updateAlphaPs1]
  have := ne_of_gt hd₁; have := ne_of_gt hd₂
  field_simp; ring

private lemma coeff_prod_cap_pos {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) :
    0 < (∏ k ∈ Finset.univ.erase i, sourceUtility p x k) * pairCapacity p x i :=
  mul_pos (Finset.prod_pos fun k _ ↦ hx.sourceUtility_pos k) (hx.pairCapacity_pos i)

/-- Linear-fractional monotonicity/antitonicity of `nashObjective` in $P_i^{s1} \in [0, P_0^s]$
(`arXiv:1611.04145v1`, Section III.B and Appendix A, equations `(19)`–`(20)`): writing the slope
factor $\Delta_i = \eta T |h_i|^2 P_i^{s0} \beta_i - (E_{-i} - \varphi)$, the map
$q \mapsto \Phi(\mathrm{updatePs1}\,x\,i\,q)$ is monotone on $[0, P_0^s]$ when $\Delta_i \ge 0$
(strictly when $\Delta_i > 0$, $\alpha_i > 0$) and antitone when $\Delta_i \le 0$ (strictly when
$\Delta_i < 0$, $\alpha_i > 0$). -/
theorem nashObjective_ps1_monotone_or_antitone {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x : Strategy N} (hx : IsFeasible p x) (i : Fin N) :
    let Δ := p.η * p.T * p.hSq i * x.ps0 i * x.β i -
      ((harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) - relayEnergyCost p x)
    (0 ≤ Δ → MonotoneOn (fun q ↦ nashObjective p (updatePs1 x i q)) (Set.Icc 0 p.P₀s)) ∧
    (0 < Δ → 0 < x.α i →
      StrictMonoOn (fun q ↦ nashObjective p (updatePs1 x i q)) (Set.Icc 0 p.P₀s)) ∧
    (Δ ≤ 0 → AntitoneOn (fun q ↦ nashObjective p (updatePs1 x i q)) (Set.Icc 0 p.P₀s)) ∧
    (Δ < 0 → 0 < x.α i →
      StrictAntiOn (fun q ↦ nashObjective p (updatePs1 x i q)) (Set.Icc 0 p.P₀s)) := by
  intro Δ
  have hK := coeff_prod_cap_pos hx i
  have hα_nn : 0 ≤ x.α i := hx.timeSplitting.α_nonneg i
  have hD_pos : 0 < x.ps0 i * x.β i := mul_pos (hx.ps0_pos i) (hx.β_pos i)
  have hden : ∀ {q : ℝ}, q ∈ Set.Icc 0 p.P₀s → 0 < x.α i * q + x.ps0 i * x.β i := fun hq ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hα_nn hq.1) hD_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hΔ q₁ hq₁ q₂ hq₂ hle
    dsimp only
    rw [updatePs1_eq_updateAlphaPs1, updatePs1_eq_updateAlphaPs1, ← sub_nonneg,
      nashObjective_updateAlphaPs1_sub p x i (hden hq₁) (hden hq₂),
      show x.α i * q₂ - x.α i * q₁ = x.α i * (q₂ - q₁) by ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK) hΔ) (mul_nonneg hα_nn (by linarith)))
      (le_of_lt (mul_pos (hden hq₁) (hden hq₂)))
  · intro hΔ hα_pos q₁ hq₁ q₂ hq₂ hlt
    dsimp only
    rw [updatePs1_eq_updateAlphaPs1, updatePs1_eq_updateAlphaPs1, ← sub_pos,
      nashObjective_updateAlphaPs1_sub p x i (hden hq₁) (hden hq₂),
      show x.α i * q₂ - x.α i * q₁ = x.α i * (q₂ - q₁) by ring]
    exact div_pos (mul_pos (mul_pos hK hΔ) (mul_pos hα_pos (by linarith)))
      (mul_pos (hden hq₁) (hden hq₂))
  · intro hΔ q₁ hq₁ q₂ hq₂ hle
    dsimp only
    have hsub_le :
        nashObjective p (updatePs1 x i q₂) - nashObjective p (updatePs1 x i q₁) ≤ 0 := by
      rw [updatePs1_eq_updateAlphaPs1, updatePs1_eq_updateAlphaPs1,
        nashObjective_updateAlphaPs1_sub p x i (hden hq₁) (hden hq₂),
        show x.α i * q₂ - x.α i * q₁ = x.α i * (q₂ - q₁) by ring]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK) hΔ)
          (mul_nonneg hα_nn (by linarith)))
        (le_of_lt (mul_pos (hden hq₁) (hden hq₂)))
    linarith
  · intro hΔ hα_pos q₁ hq₁ q₂ hq₂ hlt
    dsimp only
    have hsub_lt :
        nashObjective p (updatePs1 x i q₂) - nashObjective p (updatePs1 x i q₁) < 0 := by
      rw [updatePs1_eq_updateAlphaPs1, updatePs1_eq_updateAlphaPs1,
        nashObjective_updateAlphaPs1_sub p x i (hden hq₁) (hden hq₂),
        show x.α i * q₂ - x.α i * q₁ = x.α i * (q₂ - q₁) by ring]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hΔ) (mul_pos hα_pos (by linarith)))
        (mul_pos (hden hq₁) (hden hq₂))
    linarith

private lemma isFeasible_updateAlphaPs1 {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) {i : Fin N} {a q : ℝ} (ha0 : 0 ≤ a)
    (hmax_eq : maxAlpha (updateAlphaPs1 x i a q) = maxAlpha x)
    (hq0 : 0 ≤ q) (hq_top : q ≤ p.P₀s)
    (hUR : 0 < relayUtility p (updateAlphaPs1 x i a q)) :
    IsFeasible p (updateAlphaPs1 x i a q) := by
  set y := updateAlphaPs1 x i a q
  have hts : IsTimeSplitting y := by
    rw [isTimeSplitting_iff, hmax_eq]
    refine ⟨fun k ↦ ?_, hx.timeSplitting.β_nonneg, hx.timeSplitting.γ_nonneg,
      hx.timeSplitting.sum_eq_one⟩
    by_cases hk : k = i
    · subst hk; simpa [y, updateAlphaPs1] using ha0
    · simpa [y, updateAlphaPs1, hk] using hx.timeSplitting.α_nonneg k
  have hpv : IsPowerValid p y := by
    rw [isPowerValid_iff]
    refine ⟨fun k ↦ ?_, (isPowerValid_iff.mp hx.powerValid).2.1,
      (isPowerValid_iff.mp hx.powerValid).2.2⟩
    by_cases hk : k = i
    · subst hk; simpa [y, updateAlphaPs1] using And.intro hq0 hq_top
    · simpa [y, updateAlphaPs1, hk] using (isPowerValid_iff.mp hx.powerValid).1 k
  have hu_pos : ∀ k, 0 < sourceUtility p y k := fun k ↦ by
    by_cases hk : k = i
    · subst hk
      rw [sourceUtility_def]
      have hcap : pairCapacity p y k = pairCapacity p x k := by
        rw [pairCapacity_def, pairCapacity_def, sourceRate_def, sourceRate_def,
          relayRate_def, relayRate_def]; rfl
      rw [hcap, sourceEnergy_def]
      have h1 : y.ps1 k = q := by simp [y, updateAlphaPs1]
      have h2 : y.α k = a := by simp [y, updateAlphaPs1]
      change 0 < _ / (y.ps1 k * y.α k + x.ps0 k * x.β k)
      rw [h1, h2]
      exact div_pos (hx.pairCapacity_pos k)
        (add_pos_of_nonneg_of_pos (mul_nonneg hq0 ha0) (mul_pos (hx.ps0_pos k) (hx.β_pos k)))
    · have hsame : sourceUtility p y k = sourceUtility p x k := by
        rw [sourceUtility_def, sourceUtility_def, pairCapacity_def, pairCapacity_def,
          sourceRate_def, sourceRate_def, relayRate_def, relayRate_def,
          sourceEnergy_def, sourceEnergy_def]; simp [y, updateAlphaPs1, hk]
      rw [hsame]; exact hx.sourceUtility_pos k
  exact isFeasible_iff.mpr ⟨hts, isQoSTime_iff.mpr fun k ↦ isQoSTime_iff.mp hx.qosTime k,
    hpv, hu_pos, hUR⟩

private lemma isFeasible_updatePs1_P0s {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (i : Fin N) :
    IsFeasible p (updatePs1 x i p.P₀s) := by
  rw [updatePs1_eq_updateAlphaPs1]
  refine isFeasible_updateAlphaPs1 hx (hx.timeSplitting.α_nonneg i) ?_
    (le_of_lt p.P₀s_pos) le_rfl ?_
  · rw [maxAlpha_def, maxAlpha_def]; congr 1; ext k; simp [updateAlphaPs1]
  · rw [relayUtility_updateAlphaPs1]
    have hcur := hx.relayUtility_pos
    rw [← updateAlphaPs1_self x i, relayUtility_updateAlphaPs1] at hcur
    have hle := mul_le_mul_of_nonneg_left (hx.powerValid.ps1_le i) (hx.timeSplitting.α_nonneg i)
    have hH : 0 ≤ p.η * p.T * p.hSq i :=
      mul_nonneg (mul_nonneg (le_of_lt p.η_pos) (le_of_lt p.T_pos)) (le_of_lt (p.hSq_pos i))
    linarith [mul_le_mul_of_nonneg_left hle hH]

private lemma isFeasible_updatePs1_zero_of_slope_nonpos {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x : Strategy N} (hx : IsFeasible p x) {i : Fin N}
    (hslope : p.η * p.T * p.hSq i * x.ps0 i * x.β i ≤
      (harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) - relayEnergyCost p x) :
    IsFeasible p (updatePs1 x i 0) := by
  rw [updatePs1_eq_updateAlphaPs1]
  refine isFeasible_updateAlphaPs1 hx (hx.timeSplitting.α_nonneg i) ?_
    le_rfl (le_of_lt p.P₀s_pos) ?_
  · rw [maxAlpha_def, maxAlpha_def]; congr 1; ext k; simp [updateAlphaPs1]
  · rw [relayUtility_updateAlphaPs1]
    linarith [mul_pos (mul_pos (mul_pos (mul_pos p.η_pos p.T_pos) (p.hSq_pos i))
      (hx.ps0_pos i)) (hx.β_pos i)]

/-- Every feasible strategy is dominated in `nashObjective` by a feasible binary energy strategy
sharing the exact same `(α, β, γ, ps0, pr)` coordinates (`arXiv:1611.04145v1`, Section III.B and
Appendix A). -/
theorem exists_binaryEnergy_dominating {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) :
    ∃ x', IsFeasible p x' ∧ IsBinaryEnergy p x' ∧
      x'.α = x.α ∧ x'.β = x.β ∧ x'.γ = x.γ ∧ x'.ps0 = x.ps0 ∧ x'.pr = x.pr ∧
      nashObjective p x ≤ nashObjective p x' := by
  suffices ∀ s : Finset (Fin N), ∃ x', IsFeasible p x' ∧
      (∀ i ∈ s, IsDedicator p x' i ∨ IsEnjoyer x' i) ∧
      x'.α = x.α ∧ x'.β = x.β ∧ x'.γ = x.γ ∧ x'.ps0 = x.ps0 ∧ x'.pr = x.pr ∧
      nashObjective p x ≤ nashObjective p x' by
    obtain ⟨x', hfeas', hbin, hrest⟩ := this Finset.univ
    exact ⟨x', hfeas', isBinaryEnergy_iff.mpr fun i ↦ hbin i (Finset.mem_univ i), hrest⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨x, hx, fun _ h ↦ False.elim (Finset.notMem_empty _ h), rfl, rfl, rfl, rfl, rfl, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, hbins, hα, hβ, hγ, hps0, hpr, hle⟩ := ih
    set Δ := p.η * p.T * p.hSq i * y.ps0 i * y.β i -
      ((harvestedEnergy p y - p.η * p.T * y.α i * y.ps1 i * p.hSq i) - relayEnergyCost p y)
    have hmono := nashObjective_ps1_monotone_or_antitone hy i
    have hqi_mem : y.ps1 i ∈ Set.Icc 0 p.P₀s :=
      ⟨hy.powerValid.ps1_nonneg i, hy.powerValid.ps1_le i⟩
    have hself : updatePs1 y i (y.ps1 i) = y := by
      rw [updatePs1_eq_updateAlphaPs1, updateAlphaPs1_self]
    by_cases hΔ : 0 ≤ Δ
    · refine ⟨updatePs1 y i p.P₀s, isFeasible_updatePs1_P0s hy i, fun k hk ↦ ?_,
        hα, hβ, hγ, hps0, hpr, ?_⟩
      · rcases Finset.mem_insert.mp hk with rfl | hks
        · left; simp
        · simpa [show k ≠ i from fun h ↦ hi (h ▸ hks)] using hbins k hks
      · have hstep := hmono.1 hΔ hqi_mem ⟨le_of_lt p.P₀s_pos, le_rfl⟩ (hy.powerValid.ps1_le i)
        dsimp only at hstep; rw [hself] at hstep; exact le_trans hle hstep
    · push Not at hΔ
      refine ⟨updatePs1 y i 0, isFeasible_updatePs1_zero_of_slope_nonpos hy (by linarith),
        fun k hk ↦ ?_, hα, hβ, hγ, hps0, hpr, ?_⟩
      · rcases Finset.mem_insert.mp hk with rfl | hks
        · right; simp
        · simpa [show k ≠ i from fun h ↦ hi (h ▸ hks)] using hbins k hks
      · have hstep := hmono.2.2.1 (le_of_lt hΔ) ⟨le_rfl, le_of_lt p.P₀s_pos⟩ hqi_mem
          (hy.powerValid.ps1_nonneg i)
        dsimp only at hstep; rw [hself] at hstep; exact le_trans hle hstep

/-- At any global maximizer of `nashObjective` over `IsFeasible`, every source $i$ with positive
energy-harvesting time fraction $\alpha_i > 0$ and non-zero linear-fractional slope is either a
dedicator ($P_i^{s1} = P_0^s$) or an enjoyer ($P_i^{s1} = 0$) (`arXiv:1611.04145v1`, Section III.B
and Appendix A). -/
theorem isBinaryEnergy_of_maximizer {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (hmax : ∀ y, IsFeasible p y → nashObjective p y ≤ nashObjective p x)
    {i : Fin N} (hα : 0 < x.α i)
    (hslope : p.η * p.T * p.hSq i * x.ps0 i * x.β i ≠
      (harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) - relayEnergyCost p x) :
    IsDedicator p x i ∨ IsEnjoyer x i := by
  have hmono := nashObjective_ps1_monotone_or_antitone hx i
  have hqi_mem : x.ps1 i ∈ Set.Icc 0 p.P₀s :=
    ⟨hx.powerValid.ps1_nonneg i, hx.powerValid.ps1_le i⟩
  have hself : updatePs1 x i (x.ps1 i) = x := by
    rw [updatePs1_eq_updateAlphaPs1, updateAlphaPs1_self]
  rcases lt_or_gt_of_ne hslope with hlt | hgt
  · right; rw [isEnjoyer_iff]; by_contra hne0
    have hpos : 0 < x.ps1 i := lt_of_le_of_ne (hx.powerValid.ps1_nonneg i) (Ne.symm hne0)
    have hstrict := hmono.2.2.2 (by linarith) hα ⟨le_rfl, le_of_lt p.P₀s_pos⟩ hqi_mem hpos
    dsimp only at hstrict; rw [hself] at hstrict
    linarith [hmax _ (isFeasible_updatePs1_zero_of_slope_nonpos hx (le_of_lt hlt))]
  · left; rw [isDedicator_iff]; by_contra hne_top
    have hlt_top : x.ps1 i < p.P₀s := lt_of_le_of_ne (hx.powerValid.ps1_le i) hne_top
    have hstrict := hmono.2.1 (by linarith) hα hqi_mem ⟨le_of_lt p.P₀s_pos, le_rfl⟩ hlt_top
    dsimp only at hstrict; rw [hself] at hstrict
    linarith [hmax _ (isFeasible_updatePs1_P0s hx i)]

private lemma maxAlpha_updateAlphaPs1_eq_self {N : ℕ} [NeZero N] (x : Strategy N) (i : Fin N)
    (q : ℝ) : maxAlpha (updateAlphaPs1 x i (maxAlpha x) q) = maxAlpha x := by
  apply le_antisymm
  · rw [maxAlpha_le_iff]; intro k; by_cases hk : k = i
    · subst hk; simp [updateAlphaPs1]
    · simp [updateAlphaPs1, hk]
  · have hi : (updateAlphaPs1 x i (maxAlpha x) q).α i = maxAlpha x := by simp [updateAlphaPs1]
    linarith [le_maxAlpha (updateAlphaPs1 x i (maxAlpha x) q) i]

/-- At any global maximizer of `nashObjective` over `IsFeasible`, every dedicator $s_i$ with
strictly positive linear-fractional slope spends the maximum energy-harvesting time fraction
$\alpha_i = \max_j \alpha_j$ (`arXiv:1611.04145v1`, Section III.B). -/
theorem dedicator_alpha_eq_max_of_maximizer {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x : Strategy N} (hx : IsFeasible p x)
    (hmax : ∀ y, IsFeasible p y → nashObjective p y ≤ nashObjective p x)
    {i : Fin N} (hded : IsDedicator p x i)
    (hslope : (harvestedEnergy p x - p.η * p.T * x.α i * x.ps1 i * p.hSq i) -
      relayEnergyCost p x < p.η * p.T * p.hSq i * x.ps0 i * x.β i) :
    x.α i = maxAlpha x := by
  by_contra hne
  have hlt : x.α i < maxAlpha x := lt_of_le_of_ne (le_maxAlpha x i) hne
  set x' := updateAlphaPs1 x i (maxAlpha x) p.P₀s
  have hded_eq : x.ps1 i = p.P₀s := isDedicator_iff.mp hded
  have hUR' : 0 < relayUtility p x' := by
    rw [relayUtility_updateAlphaPs1]
    have hcur := hx.relayUtility_pos
    rw [← updateAlphaPs1_self x i, hded_eq, relayUtility_updateAlphaPs1] at hcur
    have hmul_le := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt p.P₀s_pos)
    have hH : 0 ≤ p.η * p.T * p.hSq i :=
      mul_nonneg (mul_nonneg (le_of_lt p.η_pos) (le_of_lt p.T_pos)) (le_of_lt (p.hSq_pos i))
    linarith [mul_le_mul_of_nonneg_left hmul_le hH]
  have hfeas' : IsFeasible p x' :=
    isFeasible_updateAlphaPs1 hx (le_of_lt hx.maxAlpha_pos)
      (maxAlpha_updateAlphaPs1_eq_self x i p.P₀s) (le_of_lt p.P₀s_pos) le_rfl hUR'
  have hD_pos : 0 < x.ps0 i * x.β i := mul_pos (hx.ps0_pos i) (hx.β_pos i)
  have hd₁ : 0 < x.α i * p.P₀s + x.ps0 i * x.β i :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (hx.timeSplitting.α_nonneg i) (le_of_lt p.P₀s_pos)) hD_pos
  have hd₂ : 0 < maxAlpha x * p.P₀s + x.ps0 i * x.β i :=
    add_pos (mul_pos hx.maxAlpha_pos p.P₀s_pos) hD_pos
  have hsub := nashObjective_updateAlphaPs1_sub p x i hd₁ hd₂
  rw [show updateAlphaPs1 x i (x.α i) p.P₀s = x by rw [← hded_eq, updateAlphaPs1_self]] at hsub
  have hdiff_pos : 0 < nashObjective p x' - nashObjective p x := by
    rw [hsub, show maxAlpha x * p.P₀s - x.α i * p.P₀s = (maxAlpha x - x.α i) * p.P₀s by ring]
    exact div_pos (mul_pos (mul_pos (coeff_prod_cap_pos hx i) (by linarith))
      (mul_pos (by linarith) p.P₀s_pos)) (mul_pos hd₁ hd₂)
  linarith [hmax x' hfeas']

/-- Every feasible binary-energy strategy is dominated in `nashObjective` by a feasible
binary-energy strategy in which all dedicators share the maximum energy-harvesting duration
$\alpha_i = \max_j \alpha_j$ (`arXiv:1611.04145v1`, Section III.B). -/
theorem exists_equalDedicatorTime_dominating {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x : Strategy N} (hx : IsFeasible p x) (hbin : IsBinaryEnergy p x) :
    ∃ x', IsFeasible p x' ∧ IsBinaryEnergy p x' ∧
      (∀ i, IsDedicator p x' i → x'.α i = maxAlpha x') ∧
      nashObjective p x ≤ nashObjective p x' := by
  suffices ∀ s : Finset (Fin N), ∃ x', IsFeasible p x' ∧ IsBinaryEnergy p x' ∧
      (∀ i ∈ s, IsDedicator p x' i → x'.α i = maxAlpha x') ∧
      nashObjective p x ≤ nashObjective p x' by
    obtain ⟨x', hfeas', hbin', hall, hle⟩ := this Finset.univ
    exact ⟨x', hfeas', hbin', fun i hi ↦ hall i (Finset.mem_univ i) hi, hle⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨x, hx, hbin, fun _ h ↦ False.elim (Finset.notMem_empty _ h), le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, hbiny, hs, hle⟩ := ih
    rcases isBinaryEnergy_iff.mp hbiny i with hded | henj
    · set B := (harvestedEnergy p y - p.η * p.T * y.α i * y.ps1 i * p.hSq i) -
        relayEnergyCost p y
      set HD := p.η * p.T * p.hSq i * y.ps0 i * y.β i
      have hded_eq : y.ps1 i = p.P₀s := isDedicator_iff.mp hded
      by_cases hslope : B < HD
      · set y' := updateAlphaPs1 y i (maxAlpha y) p.P₀s
        have hmax_eq : maxAlpha y' = maxAlpha y := maxAlpha_updateAlphaPs1_eq_self y i p.P₀s
        have hUR' : 0 < relayUtility p y' := by
          rw [relayUtility_updateAlphaPs1]
          have hcur := hy.relayUtility_pos
          rw [← updateAlphaPs1_self y i, hded_eq, relayUtility_updateAlphaPs1] at hcur
          have hmul_le := mul_le_mul_of_nonneg_right (le_maxAlpha y i) (le_of_lt p.P₀s_pos)
          have hH : 0 ≤ p.η * p.T * p.hSq i :=
            mul_nonneg (mul_nonneg (le_of_lt p.η_pos) (le_of_lt p.T_pos))
              (le_of_lt (p.hSq_pos i))
          linarith [mul_le_mul_of_nonneg_left hmul_le hH]
        have hfeas' : IsFeasible p y' :=
          isFeasible_updateAlphaPs1 hy (le_of_lt hy.maxAlpha_pos) hmax_eq
            (le_of_lt p.P₀s_pos) le_rfl hUR'
        have hbin' : IsBinaryEnergy p y' := isBinaryEnergy_iff.mpr fun k ↦ by
          by_cases hk : k = i
          · subst hk; left; simp [y', updateAlphaPs1]
          · simpa [y', updateAlphaPs1, hk] using isBinaryEnergy_iff.mp hbiny k
        have hs' : ∀ k ∈ insert i s, IsDedicator p y' k → y'.α k = maxAlpha y' := by
          intro k hk hdk; rw [hmax_eq]
          rcases Finset.mem_insert.mp hk with rfl | hks
          · simp [y', updateAlphaPs1]
          · have hne : k ≠ i := fun h ↦ hi (h ▸ hks)
            simpa [y', updateAlphaPs1, hne] using
              hs k hks (by simpa [y', updateAlphaPs1, hne] using hdk)
        have hD_pos : 0 < y.ps0 i * y.β i := mul_pos (hy.ps0_pos i) (hy.β_pos i)
        have hd₁ : 0 < y.α i * p.P₀s + y.ps0 i * y.β i :=
          add_pos_of_nonneg_of_pos
            (mul_nonneg (hy.timeSplitting.α_nonneg i) (le_of_lt p.P₀s_pos)) hD_pos
        have hd₂ : 0 < maxAlpha y * p.P₀s + y.ps0 i * y.β i :=
          add_pos (mul_pos hy.maxAlpha_pos p.P₀s_pos) hD_pos
        have hsub := nashObjective_updateAlphaPs1_sub p y i hd₁ hd₂
        rw [show updateAlphaPs1 y i (y.α i) p.P₀s = y by
          rw [← hded_eq, updateAlphaPs1_self]] at hsub
        have hstep : nashObjective p y ≤ nashObjective p y' := by
          rw [← sub_nonneg, hsub,
            show maxAlpha y * p.P₀s - y.α i * p.P₀s = (maxAlpha y - y.α i) * p.P₀s by ring]
          exact div_nonneg
            (mul_nonneg (mul_nonneg (le_of_lt (coeff_prod_cap_pos hy i)) (by linarith))
              (mul_nonneg (sub_nonneg.mpr (le_maxAlpha y i)) (le_of_lt p.P₀s_pos)))
            (le_of_lt (mul_pos hd₁ hd₂))
        exact ⟨y', hfeas', hbin', hs', le_trans hle hstep⟩
      · push Not at hslope
        set y' := updatePs1 y i 0
        have hfeas' : IsFeasible p y' := isFeasible_updatePs1_zero_of_slope_nonpos hy hslope
        have hbin' : IsBinaryEnergy p y' := isBinaryEnergy_iff.mpr fun k ↦ by
          by_cases hk : k = i
          · subst hk; right; simp [y']
          · simpa [y', hk] using isBinaryEnergy_iff.mp hbiny k
        have hmax_eq : maxAlpha y' = maxAlpha y := by rw [maxAlpha_def, maxAlpha_def]; rfl
        have hs' : ∀ k ∈ insert i s, IsDedicator p y' k → y'.α k = maxAlpha y' := by
          intro k hk hdk; rw [hmax_eq]
          rcases Finset.mem_insert.mp hk with rfl | hks
          · exfalso
            have hp0 : (0 : ℝ) = p.P₀s := by simpa [y'] using isDedicator_iff.mp hdk
            linarith [p.P₀s_pos]
          · have hne : k ≠ i := fun h ↦ hi (h ▸ hks)
            exact hs k hks (by simpa [y', hne] using hdk)
        have hmono := nashObjective_ps1_monotone_or_antitone hy i
        have hself : updatePs1 y i (y.ps1 i) = y := by
          rw [updatePs1_eq_updateAlphaPs1, updateAlphaPs1_self]
        have hstep := hmono.2.2.1 (by linarith) ⟨le_rfl, le_of_lt p.P₀s_pos⟩
          ⟨hy.powerValid.ps1_nonneg i, hy.powerValid.ps1_le i⟩ (hy.powerValid.ps1_nonneg i)
        dsimp only at hstep; rw [hself] at hstep
        exact ⟨y', hfeas', hbin', hs', le_trans hle hstep⟩
    · refine ⟨y, hy, hbiny, fun k hk hdk ↦ ?_, hle⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exfalso
        have h0 := isEnjoyer_iff.mp henj; have hp := isDedicator_iff.mp hdk
        linarith [p.P₀s_pos]
      · exact hs k hks hdk

private lemma swap_dedicator_diff {N : ℕ} [NeZero N] {p : NetworkParams N} {x x' : Strategy N}
    (hx : IsFeasible p x) {i j : Fin N} (hded : IsDedicator p x i) (henj : IsEnjoyer x j)
    (hα_eq : x.α i = x.α j) (hx'_ps1_i : x'.ps1 i = 0) (hx'_ps1_j : x'.ps1 j = p.P₀s)
    (hx'_ps1_other : ∀ k, k ≠ i → k ≠ j → x'.ps1 k = x.ps1 k)
    (hx'_ps0 : x'.ps0 = x.ps0) (hx'_pr : x'.pr = x.pr)
    (hx'_α : x'.α = x.α) (hx'_β : x'.β = x.β) (hx'_γ : x'.γ = x.γ) :
    let u_i := x.β i * x.ps0 i
    let u_j := x.β j * x.ps0 j
    let a := x.α i * p.P₀s
    let K := (∏ k ∈ (Finset.univ.erase i).erase j, sourceUtility p x k) *
      pairCapacity p x i * pairCapacity p x j
    0 < K ∧ 0 < u_i ∧ 0 < u_j ∧ 0 < a + u_i ∧ 0 < a + u_j ∧
      nashObjective p x - nashObjective p x' =
        K * (relayUtility p x * a * (u_i - u_j) +
          p.η * p.T * x.α i * p.P₀s * (p.hSq i - p.hSq j) * u_j * (a + u_i)) /
          (u_i * u_j * (a + u_i) * (a + u_j)) := by
  intro u_i u_j a K
  have hpi : x.ps1 i = p.P₀s := isDedicator_iff.mp hded
  have hpj : x.ps1 j = 0 := isEnjoyer_iff.mp henj
  have hij : i ≠ j := fun heq ↦ by subst heq; linarith [p.P₀s_pos]
  have hji_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (Finset.prod_pos fun k _ ↦ hx.sourceUtility_pos k) (hx.pairCapacity_pos i))
      (hx.pairCapacity_pos j)
  have hui_pos : 0 < u_i := mul_pos (hx.β_pos i) (hx.ps0_pos i)
  have huj_pos : 0 < u_j := mul_pos (hx.β_pos j) (hx.ps0_pos j)
  have ha_nn : 0 ≤ a := mul_nonneg (hx.timeSplitting.α_nonneg i) (le_of_lt p.P₀s_pos)
  have haui_pos : 0 < a + u_i := add_pos_of_nonneg_of_pos ha_nn hui_pos
  have hauj_pos : 0 < a + u_j := add_pos_of_nonneg_of_pos ha_nn huj_pos
  have hcap_eq : ∀ k, pairCapacity p x' k = pairCapacity p x k := fun k ↦ by
    rw [pairCapacity_def, pairCapacity_def, sourceRate_def, sourceRate_def,
      relayRate_def, relayRate_def, hx'_ps0, hx'_pr, hx'_β, hx'_γ]
  have hu_other : ∀ k ∈ (Finset.univ.erase i).erase j,
      sourceUtility p x' k = sourceUtility p x k := fun k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [sourceUtility_def, sourceUtility_def, hcap_eq k, sourceEnergy_def, sourceEnergy_def,
      hx'_ps1_other k hki hkj, hx'_α, hx'_ps0, hx'_β]
  have hp0i := ne_of_gt (hx.ps0_pos i); have hβi := ne_of_gt (hx.β_pos i)
  have hp0j := ne_of_gt (hx.ps0_pos j); have hβj := ne_of_gt (hx.β_pos j)
  have hprod_x : ∏ k, sourceUtility p x k = K / ((a + u_i) * u_j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hji_mem,
      sourceUtility_def, sourceUtility_def, sourceEnergy_def, sourceEnergy_def, hpi, hpj]
    dsimp [K, a, u_i, u_j]
    have : x.α i * p.P₀s + x.β i * x.ps0 i ≠ 0 := ne_of_gt haui_pos
    have : p.P₀s * x.α i + x.ps0 i * x.β i ≠ 0 := by linarith
    field_simp; ring
  have hprod_x' : ∏ k, sourceUtility p x' k = K / (u_i * (a + u_j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hji_mem,
      Finset.prod_congr rfl hu_other, sourceUtility_def, sourceUtility_def, hcap_eq i, hcap_eq j,
      sourceEnergy_def, sourceEnergy_def, hx'_ps1_i, hx'_ps1_j, hx'_α, hx'_ps0, hx'_β, ← hα_eq]
    dsimp [K, a, u_i, u_j]
    have : x.α i * p.P₀s + x.β j * x.ps0 j ≠ 0 := ne_of_gt hauj_pos
    have : p.P₀s * x.α i + x.ps0 j * x.β j ≠ 0 := by linarith
    field_simp; ring
  have hUR_diff : relayUtility p x' =
      relayUtility p x - p.η * p.T * x.α i * p.P₀s * (p.hSq i - p.hSq j) := by
    rw [relayUtility_def, relayUtility_def, harvestedEnergy_def, harvestedEnergy_def,
      relayEnergyCost_def, relayEnergyCost_def, hx'_pr, hx'_γ,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ x'.α k * x'.ps1 k * p.hSq k)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ x'.α k * x'.ps1 k * p.hSq k) hji_mem,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ x.α k * x.ps1 k * p.hSq k)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ x.α k * x.ps1 k * p.hSq k) hji_mem]
    have htail : ∑ k ∈ (Finset.univ.erase i).erase j, x'.α k * x'.ps1 k * p.hSq k =
        ∑ k ∈ (Finset.univ.erase i).erase j, x.α k * x.ps1 k * p.hSq k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hx'_α, hx'_ps1_other k hki hkj]
    rw [htail, hx'_α, hx'_ps1_i, hx'_ps1_j, hpi, hpj, ← hα_eq]; ring
  refine ⟨hK_pos, hui_pos, huj_pos, haui_pos, hauj_pos, ?_⟩
  rw [nashObjective_def, nashObjective_def, hprod_x, hprod_x', hUR_diff]
  have := ne_of_gt hui_pos; have := ne_of_gt huj_pos
  have := ne_of_gt haui_pos; have := ne_of_gt hauj_pos
  field_simp; ring

/-- Swapping energy-transmission roles from a dedicator $s_i$ to an enjoyer $s_j$ sharing the same
harvesting duration $\alpha_i = \alpha_j$ cannot increase `nashObjective` when
$\beta_j P_j^{s0} \le \beta_i P_i^{s0}$ and $|h_j|^2 \le |h_i|^2$, and strictly decreases
`nashObjective` when $\alpha_i > 0$ and $|h_j|^2 < |h_i|^2$ (`arXiv:1611.04145v1`, Section III.B
and Appendix B). -/
theorem swap_dedicator_nashObjective_ge {N : ℕ} [NeZero N] {p : NetworkParams N}
    {x x' : Strategy N} (hx : IsFeasible p x) {i j : Fin N}
    (hded : IsDedicator p x i) (henj : IsEnjoyer x j) (hα_eq : x.α i = x.α j)
    (hβp : x.β j * x.ps0 j ≤ x.β i * x.ps0 i) (hh : p.hSq j ≤ p.hSq i)
    (hx'_ps1_i : x'.ps1 i = 0) (hx'_ps1_j : x'.ps1 j = p.P₀s)
    (hx'_ps1_other : ∀ k, k ≠ i → k ≠ j → x'.ps1 k = x.ps1 k)
    (hx'_ps0 : x'.ps0 = x.ps0) (hx'_pr : x'.pr = x.pr)
    (hx'_α : x'.α = x.α) (hx'_β : x'.β = x.β) (hx'_γ : x'.γ = x.γ) :
    nashObjective p x' ≤ nashObjective p x ∧
      (0 < x.α i → p.hSq j < p.hSq i → nashObjective p x' < nashObjective p x) := by
  obtain ⟨hK, hui, huj, haui, hauj, hdiff⟩ := swap_dedicator_diff hx hded henj hα_eq
    hx'_ps1_i hx'_ps1_j hx'_ps1_other hx'_ps0 hx'_pr hx'_α hx'_β hx'_γ
  have hden := mul_pos (mul_pos (mul_pos hui huj) haui) hauj
  have ha_nn := mul_nonneg (hx.timeSplitting.α_nonneg i) (le_of_lt p.P₀s_pos)
  have hterm1 : 0 ≤ relayUtility p x * (x.α i * p.P₀s) * (x.β i * x.ps0 i - x.β j * x.ps0 j) :=
    mul_nonneg (mul_nonneg (le_of_lt hx.relayUtility_pos) ha_nn) (by linarith)
  refine ⟨?_, fun hα_pos hh_lt ↦ ?_⟩
  · have hc := mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.η_pos) (le_of_lt p.T_pos))
      (hx.timeSplitting.α_nonneg i)) (le_of_lt p.P₀s_pos)
    have hterm2 := mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hh)) (le_of_lt huj))
      (le_of_lt haui)
    have hsub_nn : 0 ≤ nashObjective p x - nashObjective p x' := by
      rw [hdiff]; exact div_nonneg (mul_nonneg (le_of_lt hK) (add_nonneg hterm1 hterm2))
        (le_of_lt hden)
    linarith
  · have hc := mul_pos (mul_pos (mul_pos p.η_pos p.T_pos) hα_pos) p.P₀s_pos
    have hterm2_pos := mul_pos (mul_pos (mul_pos hc (sub_pos.mpr hh_lt)) huj) haui
    have hsub_pos : 0 < nashObjective p x - nashObjective p x' := by
      rw [hdiff]; exact div_pos (mul_pos hK (add_pos_of_nonneg_of_pos hterm1 hterm2_pos)) hden
    linarith

/-- At any global maximizer with binary energy allocation and equal dedicator harvesting time
$\alpha_k = \max_\ell \alpha_\ell$, if $\beta_j P_j^{s0} \le \beta_i P_i^{s0}$ and $|h_j|^2 <
|h_i|^2$, then $P_j^{s1} \le P_i^{s1}$ (`arXiv:1611.04145v1`, Section III.B and Appendix B). -/
theorem dedicator_order_of_maximizer {N : ℕ} [NeZero N] {p : NetworkParams N} {x : Strategy N}
    (hx : IsFeasible p x) (hmax : ∀ y, IsFeasible p y → nashObjective p y ≤ nashObjective p x)
    (hbin : IsBinaryEnergy p x) (hα_ded : ∀ k, IsDedicator p x k → x.α k = maxAlpha x)
    {i j : Fin N} (hβp : x.β j * x.ps0 j ≤ x.β i * x.ps0 i) (hh : p.hSq j < p.hSq i) :
    x.ps1 j ≤ x.ps1 i := by
  by_contra hlt; push Not at hlt
  have hded_j : IsDedicator p x j := by
    rcases isBinaryEnergy_iff.mp hbin j with hdj | hej
    · exact hdj
    · rw [isEnjoyer_iff] at hej; linarith [hx.powerValid.ps1_nonneg i]
  have henj_i : IsEnjoyer x i := by
    rcases isBinaryEnergy_iff.mp hbin i with hdi | hei
    · rw [isDedicator_iff] at hdi; linarith [hx.powerValid.ps1_le j]
    · exact hei
  have hij : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  have hpi0 : x.ps1 i = 0 := isEnjoyer_iff.mp henj_i
  have hpj_top : x.ps1 j = p.P₀s := isDedicator_iff.mp hded_j
  have hαj : x.α j = maxAlpha x := hα_ded j hded_j
  set x₁ := updateAlphaPs1 x i (maxAlpha x) 0
  have hmax₁ : maxAlpha x₁ = maxAlpha x := maxAlpha_updateAlphaPs1_eq_self x i 0
  have hUR₁ : relayUtility p x₁ = relayUtility p x := by
    conv_rhs => rw [← updateAlphaPs1_self x i]
    rw [relayUtility_updateAlphaPs1, relayUtility_updateAlphaPs1, hpi0]; ring
  have hobj₁ : nashObjective p x₁ = nashObjective p x := by
    conv_rhs => rw [← updateAlphaPs1_self x i]
    rw [nashObjective_updateAlphaPs1, nashObjective_updateAlphaPs1, hpi0]; ring
  set x₂ : Strategy N := { x₁ with ps1 := Function.update (Function.update x.ps1 i p.P₀s) j 0 }
  have hx₂_pi : x₂.ps1 i = p.P₀s := by simp [x₂, hij]
  have hx₂_pj : x₂.ps1 j = 0 := by simp [x₂]
  have hx₂_pother : ∀ k, k ≠ i → k ≠ j → x₂.ps1 k = x.ps1 k := fun k hki hkj ↦ by
    simp [x₂, hki, hkj]
  have hx₂_αi : x₂.α i = maxAlpha x := by simp [x₂, x₁, updateAlphaPs1]
  have hx₂_αj : x₂.α j = maxAlpha x := by simpa [x₂, x₁, updateAlphaPs1, hij.symm] using hαj
  have hji_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hUR₂_gt : relayUtility p x < relayUtility p x₂ := by
    rw [relayUtility_def, relayUtility_def, harvestedEnergy_def, harvestedEnergy_def,
      relayEnergyCost_def, relayEnergyCost_def,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ x.α k * x.ps1 k * p.hSq k) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ x.α k * x.ps1 k * p.hSq k) hji_mem,
      ← Finset.add_sum_erase Finset.univ
        (fun k ↦ x₂.α k * x₂.ps1 k * p.hSq k) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ x₂.α k * x₂.ps1 k * p.hSq k) hji_mem]
    have htail : ∑ k ∈ (Finset.univ.erase i).erase j, x₂.α k * x₂.ps1 k * p.hSq k =
        ∑ k ∈ (Finset.univ.erase i).erase j, x.α k * x.ps1 k * p.hSq k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hαk : x₂.α k = x.α k := by simp [x₂, x₁, updateAlphaPs1, hki]
      rw [hαk, hx₂_pother k hki hkj]
    have hpr2 : x₂.pr = x.pr := rfl
    have hγ2 : x₂.γ = x.γ := rfl
    rw [htail, hpr2, hγ2, hx₂_αi, hx₂_αj, hx₂_pi, hx₂_pj, hpi0, hpj_top, hαj]
    linarith [mul_pos (mul_pos (mul_pos (mul_pos p.η_pos p.T_pos) hx.maxAlpha_pos) p.P₀s_pos)
      (sub_pos.mpr hh)]
  have hfeas₁ : IsFeasible p x₁ :=
    isFeasible_updateAlphaPs1 hx (le_of_lt hx.maxAlpha_pos) hmax₁
      le_rfl (le_of_lt p.P₀s_pos) (hUR₁.symm ▸ hx.relayUtility_pos)
  have hfeas₂ : IsFeasible p x₂ := by
    rw [isFeasible_iff]
    refine ⟨?_, isQoSTime_iff.mpr fun k ↦ isQoSTime_iff.mp hx.qosTime k, ?_, ?_,
      lt_trans hx.relayUtility_pos hUR₂_gt⟩
    · rw [isTimeSplitting_iff]
      have hmax₂ : maxAlpha x₂ = maxAlpha x₁ := by rw [maxAlpha_def, maxAlpha_def]
      rw [hmax₂]
      exact ⟨fun k ↦ hfeas₁.timeSplitting.α_nonneg k, fun k ↦ hfeas₁.timeSplitting.β_nonneg k,
        fun k ↦ hfeas₁.timeSplitting.γ_nonneg k, hfeas₁.timeSplitting.sum_eq_one⟩
    · rw [isPowerValid_iff]
      refine ⟨fun k ↦ ?_, (isPowerValid_iff.mp hx.powerValid).2.1,
        (isPowerValid_iff.mp hx.powerValid).2.2⟩
      by_cases hki : k = i
      · subst hki; rw [hx₂_pi]; exact ⟨le_of_lt p.P₀s_pos, le_rfl⟩
      · by_cases hkj : k = j
        · subst hkj; rw [hx₂_pj]; exact ⟨le_rfl, le_of_lt p.P₀s_pos⟩
        · rw [hx₂_pother k hki hkj]; exact (isPowerValid_iff.mp hx.powerValid).1 k
    · intro k; rw [sourceUtility_def]
      have hcap : pairCapacity p x₂ k = pairCapacity p x k := by
        rw [pairCapacity_def, pairCapacity_def, sourceRate_def, sourceRate_def,
          relayRate_def, relayRate_def]; rfl
      rw [hcap, sourceEnergy_def]
      have hp_nn : 0 ≤ x₂.ps1 k := by
        by_cases hki : k = i
        · subst hki; rw [hx₂_pi]; exact le_of_lt p.P₀s_pos
        · by_cases hkj : k = j
          · subst hkj; rw [hx₂_pj]
          · rw [hx₂_pother k hki hkj]; exact hx.powerValid.ps1_nonneg k
      exact div_pos (hx.pairCapacity_pos k) (add_pos_of_nonneg_of_pos
        (mul_nonneg hp_nn (hfeas₁.timeSplitting.α_nonneg k))
        (mul_pos (hx.ps0_pos k) (hx.β_pos k)))
  have hswap := swap_dedicator_nashObjective_ge (x := x₂) (x' := x₁) hfeas₂
    (isDedicator_iff.mpr hx₂_pi) (isEnjoyer_iff.mpr hx₂_pj) (hx₂_αi.trans hx₂_αj.symm)
    hβp (le_of_lt hh) (by simp [x₁, updateAlphaPs1])
    (by simpa [x₁, updateAlphaPs1, hij.symm] using hpj_top)
    (fun k hki hkj ↦ by simp [x₁, updateAlphaPs1, hki, hx₂_pother k hki hkj])
    rfl rfl rfl rfl rfl
  have hstrict := hswap.2 (hx₂_αi.symm ▸ hx.maxAlpha_pos) hh
  rw [hobj₁] at hstrict; linarith [hmax x₂ hfeas₂]

end

end

end Papers.arxiv_1611_04145
