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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Nat.Find

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Foundational Definitions and Entropy-Optimization Preliminaries (`arXiv:1608.05740`)

Core definitions and preliminary entropy-optimization properties from Section 1
("Introduction and Definitions") of Luke Pebody's *Proof of a Conjecture of
Kleinberg-Sawin-Speyer* (`arXiv:1608.05740`, *Discrete Analysis* 2018:13).

## Main declarations

- **Tri-coloured sum-free sets and 3-AP-free sets**: `IsTriColouredSumFree`, `sfs`, `r3`,
  `isTriColouredSumFree_of_threeAPFree`, `r3_le_sfs`.
- **Discrete distributions on `ℕ` and `Fin p`**: `IsSupportedBelow`, `IsDecreasingPMF`,
  `pmfExpectNat`, `AreCompatible`, `areCompatible_iff_exists_rv`, `finPMFToNat`, `natPMFToFin`,
  `pmfExpectFin`, `IsDecreasingFinPMF`, `AreCompatibleFin`, `areCompatibleFin_iff_areCompatible`.
- **Entropy, compatible simplex, and exponential-tilted extremizer**: `pmfEntropy`, `deltaSet`,
  `deltaPrimeSet`, `lambdaVal`, `lambdaPrimeVal`, `thetaObj`, `thetaVal`, `psiDist`, `rhoVal`,
  `optPsiDist`, Gibbs cross-entropy identity, attainment of `lambdaVal` and `thetaVal`, and
  `lambdaPrimeVal_eq_log_thetaVal`.

## Source correspondence

In Section 1 ("Introduction and Definitions") of `pebody.tex`:
- Tri-coloured sum-free sets (`\mathrm{sfs}`), 3-AP-free sets (`r_3`),
  and $r_3(G) \le \mathrm{sfs}(G)$:
  `IsTriColouredSumFree`, `sfs`, `r3`, `isTriColouredSumFree_of_threeAPFree`, `r3_le_sfs`.
- Compatible triples, decreasing distributions, expectations, and embeddings:
  `IsSupportedBelow`, `IsDecreasingPMF`, `pmfExpectNat`, `AreCompatible`,
  `areCompatible_iff_exists_rv`, `finPMFToNat`, `natPMFToFin`, `pmfExpectFin`,
  `IsDecreasingFinPMF`, `AreCompatibleFin`.
- Sets $\Delta_p, \Delta'_p$, maxima $\lambda_p, \lambda'_p$, $\theta_p$, and optimizer $\psi_\rho$:
  `pmfEntropy`, `deltaSet`, `deltaPrimeSet`, `lambdaVal`, `lambdaPrimeVal`, `thetaObj`, `thetaVal`,
  `psiDist`, `rhoVal`, `optPsiDist`, `pmfEntropy_psiDist_rhoVal`,
  `pmfEntropy_eq_log_thetaVal_iff_of_mem_deltaPrimeSet`, `lambdaPrimeVal_eq_log_thetaVal`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1608_05740

/-! ### Part A: Tri-Coloured Sum-Free Sets and 3-AP-Free Sets -/

section TriColouredSumFree

/-- A family of triples `(a i, b i, c i)` in an abelian group `G` indexed by `ι` is *tri-coloured
sum-free* if `a i + b j + c k = 0` holds iff `i = j` and `j = k`. -/
def IsTriColouredSumFree {G ι : Type*} [AddCommGroup G] (a b c : ι → G) : Prop :=
  ∀ i j k : ι, a i + b j + c k = 0 ↔ i = j ∧ j = k

/-- Definitional unfolding of `IsTriColouredSumFree`. -/
lemma isTriColouredSumFree_def {G ι : Type*} [AddCommGroup G] (a b c : ι → G) :
    IsTriColouredSumFree a b c ↔ ∀ i j k : ι, a i + b j + c k = 0 ↔ i = j ∧ j = k := Iff.rfl

/-- Characterization of `IsTriColouredSumFree`. -/
@[simp, grind =] lemma isTriColouredSumFree_iff {G ι : Type*} [AddCommGroup G] (a b c : ι → G) :
    IsTriColouredSumFree a b c ↔ ∀ i j k : ι, a i + b j + c k = 0 ↔ i = j ∧ j = k := Iff.rfl

/-- The first coordinate map of a tri-coloured sum-free triple family is injective. -/
theorem IsTriColouredSumFree.injective_fst {G ι : Type*} [AddCommGroup G] {a b c : ι → G}
    (h : IsTriColouredSumFree a b c) : Function.Injective a := fun i₁ i₂ ha ↦ by
  have h0 : a i₂ + b i₂ + c i₂ = 0 := (h i₂ i₂ i₂).2 ⟨rfl, rfl⟩
  rw [← ha] at h0; exact ((h i₁ i₂ i₂).1 h0).1

/-- Any finite tri-coloured sum-free family in `G` has size at most `Fintype.card G`. -/
theorem isTriColouredSumFree_card_le_card {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    {a b c : ι → G} (h : IsTriColouredSumFree a b c) : Fintype.card ι ≤ Fintype.card G :=
  Fintype.card_le_of_injective a h.injective_fst

/-- Maximum cardinality `sfs(G)` of a tri-coloured sum-free set in a finite abelian group `G`. -/
noncomputable def sfs (G : Type*) [AddCommGroup G] [Fintype G] : ℕ := by
  classical
  exact Nat.findGreatest (fun m ↦ ∃ a b c : Fin m → G, IsTriColouredSumFree a b c)
    (Fintype.card G)

/-- Definitional unfolding of `sfs`. -/
lemma sfs_def (G : Type*) [AddCommGroup G] [Fintype G] : sfs G = by
    classical
    exact Nat.findGreatest (fun m ↦ ∃ a b c : Fin m → G, IsTriColouredSumFree a b c)
      (Fintype.card G) := rfl

/-- `sfs G` is at most `Fintype.card G`. -/
theorem sfs_le_card (G : Type*) [AddCommGroup G] [Fintype G] : sfs G ≤ Fintype.card G := by
  classical exact Nat.findGreatest_le _

/-- There exists a tri-coloured sum-free family in `G` of cardinality `sfs G`. -/
theorem exists_isTriColouredSumFree_sfs (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ a b c : Fin (sfs G) → G, IsTriColouredSumFree a b c := by
  classical
  exact Nat.findGreatest_spec
    (P := fun m ↦ ∃ a b c : Fin m → G, IsTriColouredSumFree a b c)
    (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩

/-- Any finite tri-coloured sum-free family in `G` has cardinality at most `sfs G`. -/
theorem card_le_sfs {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    {a b c : ι → G} (h : IsTriColouredSumFree a b c) : Fintype.card ι ≤ sfs G := by
  classical
  refine Nat.le_findGreatest (isTriColouredSumFree_card_le_card h) ?_
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact ⟨a ∘ e, b ∘ e, c ∘ e, fun i j k ↦ by
    simpa only [Function.comp_apply, e.apply_eq_iff_eq] using h (e i) (e j) (e k)⟩

/-- Maximum cardinality `r_3(G)` of a 3-AP-free subset of a finite abelian group `G`. -/
noncomputable def r3 (G : Type*) [AddCommGroup G] [Fintype G] : ℕ := by
  classical exact addRothNumber (Finset.univ : Finset G)

/-- Definitional unfolding of `r3`. -/
lemma r3_def (G : Type*) [AddCommGroup G] [Fintype G] :
    r3 G = by classical exact addRothNumber (Finset.univ : Finset G) := rfl

/-- `r3 G` is at most `Fintype.card G`. -/
theorem r3_le_card (G : Type*) [AddCommGroup G] [Fintype G] : r3 G ≤ Fintype.card G := by
  classical exact (addRothNumber_le _).trans_eq Finset.card_univ

/-- There exists a 3-AP-free subset `X` of `G` of cardinality `r3 G`. -/
theorem exists_threeAPFree_r3 (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ X : Finset G, X.card = r3 G ∧ ThreeAPFree (X : Set G) := by
  classical obtain ⟨X, -, h⟩ := addRothNumber_spec (Finset.univ : Finset G); exact ⟨X, h⟩

/-- Every 3-AP-free finite subset of `G` has cardinality at most `r3 G`. -/
theorem card_le_r3_of_threeAPFree {G : Type*} [AddCommGroup G] [Fintype G]
    {X : Finset G} (hX : ThreeAPFree (X : Set G)) : X.card ≤ r3 G := by
  classical exact hX.le_addRothNumber (Finset.subset_univ X)

/-- If `X` has no three-term arithmetic progression, then `{(x, x, -2 • x) : x ∈ X}` is a
tri-coloured sum-free set in `G`. -/
theorem isTriColouredSumFree_of_threeAPFree {G : Type*} [AddCommGroup G]
    {X : Finset G} (hX : ThreeAPFree (X : Set G)) : IsTriColouredSumFree
      (fun x : X ↦ (x : G)) (fun x : X ↦ (x : G)) (fun x : X ↦ -(2 • (x : G))) := by
  intro i j k; constructor
  · intro hsum
    have hap : (i : G) + (j : G) = (k : G) + (k : G) := sub_eq_zero.1
      (by simpa [two_nsmul, sub_eq_add_neg] using hsum)
    exact ⟨Subtype.ext ((hX i.2 k.2 j.2 hap).trans (hX.eq_right i.2 k.2 j.2 hap)),
      Subtype.ext (hX.eq_right i.2 k.2 j.2 hap).symm⟩
  · rintro ⟨rfl, rfl⟩; simp [two_nsmul]

/-- For every finite abelian group `G`, `r3 G ≤ sfs G`. -/
theorem r3_le_sfs (G : Type*) [AddCommGroup G] [Fintype G] : r3 G ≤ sfs G := by
  obtain ⟨X, hcard, hX⟩ := exists_threeAPFree_r3 G
  have hle := card_le_sfs (isTriColouredSumFree_of_threeAPFree hX)
  rwa [Fintype.card_coe, hcard] at hle

end TriColouredSumFree

/-! ### Part B: Discrete Distributions on `ℕ` and `Fin p` -/

section Distributions

/-- A probability distribution `π : PMF ℕ` is supported below `p` if `π n = 0` for all `p ≤ n`. -/
def IsSupportedBelow (p : ℕ) (π : PMF ℕ) : Prop := ∀ n : ℕ, p ≤ n → π n = 0

/-- Definitional unfolding of `IsSupportedBelow`. -/
lemma isSupportedBelow_def (p : ℕ) (π : PMF ℕ) :
    IsSupportedBelow p π ↔ ∀ n : ℕ, p ≤ n → π n = 0 := Iff.rfl

/-- Characterization of `IsSupportedBelow`. -/
@[simp, grind =] lemma isSupportedBelow_iff (p : ℕ) (π : PMF ℕ) :
    IsSupportedBelow p π ↔ ∀ n : ℕ, p ≤ n → π n = 0 := Iff.rfl

/-- `IsSupportedBelow p π` holds iff every element of `π.support` is strictly below `p`. -/
lemma isSupportedBelow_iff_support_subset {p : ℕ} {π : PMF ℕ} :
    IsSupportedBelow p π ↔ ∀ x ∈ π.support, x < p := ⟨fun h x hx ↦ by
  by_contra hle; exact ((π.mem_support_iff x).1 hx) (h x (Nat.le_of_not_lt hle)), fun h n hn ↦ by
  by_contra hne; exact absurd (h n ((π.mem_support_iff n).2 hne)) (Nat.not_lt_of_ge hn)⟩

/-- Monotonicity of `IsSupportedBelow` in the support threshold `p`. -/
lemma IsSupportedBelow.mono {p q : ℕ} {π : PMF ℕ} (hpq : p ≤ q) (h : IsSupportedBelow p π) :
    IsSupportedBelow q π := fun n hn ↦ h n (hpq.trans hn)

/-- Pointwise vanishing of `π` at indices `n ≥ p`. -/
lemma IsSupportedBelow.apply_eq_zero {p n : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π)
    (hn : p ≤ n) : π n = 0 := h n hn

/-- Real-valued vanishing of `(π n).toReal` at indices `n ≥ p`. -/
lemma IsSupportedBelow.toReal_eq_zero {p n : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π)
    (hn : p ≤ n) : (π n).toReal = 0 := by rw [h n hn, ENNReal.toReal_zero]

/-- Any `p` for which `IsSupportedBelow p π` holds is strictly positive. -/
lemma pos_of_isSupportedBelow {p : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π) : 0 < p := by
  obtain ⟨x, hx⟩ := π.support_nonempty
  exact lt_of_le_of_lt (Nat.zero_le x) (isSupportedBelow_iff_support_subset.1 h x hx)

/-- If `IsSupportedBelow p π`, the values of `π` on `Finset.range p` sum to `1` in `ℝ≥0∞`. -/
lemma sum_range_eq_one_of_isSupportedBelow {p : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π) :
    ∑ k ∈ Finset.range p, π k = 1 := by
  rw [← π.tsum_coe]; symm; exact tsum_eq_sum fun k hk ↦ h k (Nat.le_of_not_lt (by simpa using hk))

/-- If `IsSupportedBelow p π`, the real probabilities `(π k).toReal` on `Finset.range p` sum
to `1`. -/
lemma sum_range_toReal_eq_one_of_isSupportedBelow {p : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π) :
    ∑ k ∈ Finset.range p, (π k).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun k _ ↦ π.apply_ne_top k, sum_range_eq_one_of_isSupportedBelow h,
    ENNReal.toReal_one]

/-- A discrete distribution `π : PMF ℕ` is *decreasing* if `π 0 ≥ π 1 ≥ ...`. -/
def IsDecreasingPMF (π : PMF ℕ) : Prop := Antitone π

/-- Definitional unfolding of `IsDecreasingPMF`. -/
lemma isDecreasingPMF_def (π : PMF ℕ) : IsDecreasingPMF π ↔ Antitone π := Iff.rfl

/-- Characterization of `IsDecreasingPMF`. -/
@[simp, grind =] lemma isDecreasingPMF_iff (π : PMF ℕ) :
    IsDecreasingPMF π ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → π j ≤ π i := Iff.rfl

/-- A decreasing `PMF ℕ` has antitone real probabilities `k ↦ (π k).toReal`. -/
lemma IsDecreasingPMF.toReal_antitone {π : PMF ℕ} (h : IsDecreasingPMF π) :
    Antitone (fun k ↦ (π k).toReal) := fun _ _ hij ↦ ENNReal.toReal_mono (π.apply_ne_top _) (h hij)

/-- `IsDecreasingPMF π` is equivalent to `π (k + 1) ≤ π k` for all `k`. -/
lemma isDecreasingPMF_iff_succ (π : PMF ℕ) : IsDecreasingPMF π ↔ ∀ k : ℕ, π (k + 1) ≤ π k :=
  ⟨fun h k ↦ h (Nat.le_succ k), fun h _ _ hij ↦ by
    induction hij with | refl => exact le_rfl | step _ ih => exact (h _).trans ih⟩

/-- `IsDecreasingPMF π` is equivalent to `(π (k + 1)).toReal ≤ (π k).toReal` for all `k`. -/
lemma isDecreasingPMF_iff_toReal (π : PMF ℕ) :
    IsDecreasingPMF π ↔ ∀ k : ℕ, (π (k + 1)).toReal ≤ (π k).toReal := by
  rw [isDecreasingPMF_iff_succ]
  exact forall_congr' fun k ↦ (ENNReal.toReal_le_toReal (π.apply_ne_top _) (π.apply_ne_top _)).symm

/-- Expected value `∑' k, (π k).toReal * k` of a discrete distribution `π : PMF ℕ`. -/
noncomputable def pmfExpectNat (π : PMF ℕ) : ℝ := ∑' k : ℕ, (π k).toReal * (k : ℝ)

/-- Definitional unfolding of `pmfExpectNat`. -/
lemma pmfExpectNat_def (π : PMF ℕ) : pmfExpectNat π = ∑' k : ℕ, (π k).toReal * (k : ℝ) := rfl

/-- If `IsSupportedBelow p π`, the expectation series is summable. -/
lemma summable_mul_of_isSupportedBelow {p : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π) :
    Summable (fun k : ℕ ↦ (π k).toReal * (k : ℝ)) :=
  summable_of_ne_finset_zero (s := Finset.range p) fun k hk ↦ by
    rw [h.toReal_eq_zero (Nat.le_of_not_lt (by simpa using hk)), zero_mul]

/-- If `IsSupportedBelow p π`, `pmfExpectNat π` equals the finite sum over `Finset.range p`. -/
lemma pmfExpectNat_eq_sum_range {p : ℕ} {π : PMF ℕ} (h : IsSupportedBelow p π) :
    pmfExpectNat π = ∑ k ∈ Finset.range p, (π k).toReal * (k : ℝ) :=
  tsum_eq_sum fun k hk ↦ by rw [h.toReal_eq_zero (Nat.le_of_not_lt (by simpa using hk)), zero_mul]

/-- `pmfExpectNat π` is nonnegative. -/
lemma pmfExpectNat_nonneg (π : PMF ℕ) : 0 ≤ pmfExpectNat π :=
  tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)

/-- Expectation of a point mass `PMF.pure n` is `(n : ℝ)`. -/
@[simp] lemma pmfExpectNat_pure (n : ℕ) : pmfExpectNat (PMF.pure n) = (n : ℝ) := by
  rw [pmfExpectNat_def, tsum_eq_single n]; · simp
  · intro k hk; simp [PMF.pure_apply, hk]

/-- Three discrete distributions `π₁, π₂, π₃ : PMF ℕ` are *compatible* if there exist a joint
coupling `μ : PMF (ℕ × ℕ × ℕ)` with marginals `π₁, π₂, π₃` and a constant `c : ℕ` such that
`t.1 + t.2.1 + t.2.2 = c` on `μ.support`. -/
def AreCompatible (π₁ π₂ π₃ : PMF ℕ) : Prop :=
  ∃ (μ : PMF (ℕ × ℕ × ℕ)) (c : ℕ),
    μ.map (fun t ↦ t.1) = π₁ ∧ μ.map (fun t ↦ t.2.1) = π₂ ∧ μ.map (fun t ↦ t.2.2) = π₃ ∧
    ∀ t ∈ μ.support, t.1 + t.2.1 + t.2.2 = c

/-- Definitional unfolding of `AreCompatible`. -/
lemma areCompatible_def (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔ ∃ (μ : PMF (ℕ × ℕ × ℕ)) (c : ℕ),
      μ.map (fun t ↦ t.1) = π₁ ∧ μ.map (fun t ↦ t.2.1) = π₂ ∧
      μ.map (fun t ↦ t.2.2) = π₃ ∧ ∀ t ∈ μ.support, t.1 + t.2.1 + t.2.2 = c := Iff.rfl

/-- Characterization of `AreCompatible`. -/
lemma areCompatible_iff (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔ ∃ (μ : PMF (ℕ × ℕ × ℕ)) (c : ℕ),
      μ.map (fun t ↦ t.1) = π₁ ∧ μ.map (fun t ↦ t.2.1) = π₂ ∧
      μ.map (fun t ↦ t.2.2) = π₃ ∧ ∀ t ∈ μ.support, t.1 + t.2.1 + t.2.2 = c := Iff.rfl

/-- Swapping the first two distributions preserves compatibility. -/
theorem AreCompatible.symm₁₂ {π₁ π₂ π₃ : PMF ℕ} (h : AreCompatible π₁ π₂ π₃) :
    AreCompatible π₂ π₁ π₃ := by
  obtain ⟨μ, c, h₁, h₂, h₃, hc⟩ := h
  refine ⟨μ.map (fun t ↦ (t.2.1, t.1, t.2.2)), c, ?_, ?_, ?_, fun u hu ↦ ?_⟩
  · simpa [PMF.map_comp, Function.comp_def] using h₂
  · simpa [PMF.map_comp, Function.comp_def] using h₁
  · simpa [PMF.map_comp, Function.comp_def] using h₃
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ μ u).1 hu
    have hct := hc t ht; dsimp at hct ⊢; omega

/-- Swapping the last two distributions preserves compatibility. -/
theorem AreCompatible.symm₂₃ {π₁ π₂ π₃ : PMF ℕ} (h : AreCompatible π₁ π₂ π₃) :
    AreCompatible π₁ π₃ π₂ := by
  obtain ⟨μ, c, h₁, h₂, h₃, hc⟩ := h
  refine ⟨μ.map (fun t ↦ (t.1, t.2.2, t.2.1)), c, ?_, ?_, ?_, fun u hu ↦ ?_⟩
  · simpa [PMF.map_comp, Function.comp_def] using h₁
  · simpa [PMF.map_comp, Function.comp_def] using h₃
  · simpa [PMF.map_comp, Function.comp_def] using h₂
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ μ u).1 hu
    have hct := hc t ht; dsimp at hct ⊢; omega

/-- Swapping the first and third distributions preserves compatibility. -/
theorem AreCompatible.symm₁₃ {π₁ π₂ π₃ : PMF ℕ} (h : AreCompatible π₁ π₂ π₃) :
    AreCompatible π₃ π₂ π₁ := h.symm₁₂.symm₂₃.symm₁₂

/-- Cyclic permutation preserves compatibility. -/
theorem AreCompatible.cycle₁₂₃ {π₁ π₂ π₃ : PMF ℕ} (h : AreCompatible π₁ π₂ π₃) :
    AreCompatible π₂ π₃ π₁ := h.symm₁₂.symm₂₃

/-- Compatibility is symmetric in the first two arguments. -/
theorem areCompatible_comm₁₂ (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔ AreCompatible π₂ π₁ π₃ := ⟨AreCompatible.symm₁₂, AreCompatible.symm₁₂⟩

/-- Compatibility is symmetric in the last two arguments. -/
theorem areCompatible_comm₂₃ (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔ AreCompatible π₁ π₃ π₂ := ⟨AreCompatible.symm₂₃, AreCompatible.symm₂₃⟩

/-- Compatibility is symmetric in the first and third arguments. -/
theorem areCompatible_comm₁₃ (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔ AreCompatible π₃ π₂ π₁ := ⟨AreCompatible.symm₁₃, AreCompatible.symm₁₃⟩

/-- Any permutation of three compatible distributions remains compatible. -/
theorem AreCompatible.perm {f : Fin 3 → PMF ℕ} (σ : Equiv.Perm (Fin 3))
    (h : AreCompatible (f 0) (f 1) (f 2)) :
    AreCompatible (f (σ 0)) (f (σ 1)) (f (σ 2)) := by
  obtain ⟨μ, c, h₁, h₂, h₃, hc⟩ := h
  let g : ℕ × ℕ × ℕ → Fin 3 → ℕ := fun t ↦ ![t.1, t.2.1, t.2.2]
  have hmarg : ∀ k : Fin 3, μ.map (fun t ↦ g t k) = f k := fun k ↦ by
    fin_cases k <;> simp [g, h₁, h₂, h₃]
  refine ⟨μ.map (fun t ↦ (g t (σ 0), g t (σ 1), g t (σ 2))), c, ?_, ?_, ?_, fun u hu ↦ ?_⟩
  · simpa [PMF.map_comp, Function.comp_def] using hmarg (σ 0)
  · simpa [PMF.map_comp, Function.comp_def] using hmarg (σ 1)
  · simpa [PMF.map_comp, Function.comp_def] using hmarg (σ 2)
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ μ u).1 hu
    have hsum : g t (σ 0) + g t (σ 1) + g t (σ 2) = g t 0 + g t 1 + g t 2 := by
      simpa [Fin.sum_univ_three] using
        Fintype.sum_equiv σ (fun i ↦ g t (σ i)) (fun i ↦ g t i) (fun _ ↦ rfl)
    exact hsum.trans (by simpa [g] using hc t ht)

private lemma exists_rv_of_areCompatible {π₁ π₂ π₃ : PMF ℕ} (h : AreCompatible π₁ π₂ π₃) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ X₃ : Ω → ℕ) (c : ℕ), Measurable X₁ ∧ Measurable X₂ ∧ Measurable X₃ ∧
        P.map X₁ = π₁.toMeasure ∧ P.map X₂ = π₂.toMeasure ∧ P.map X₃ = π₃.toMeasure ∧
        ∀ ω : Ω, X₁ ω + X₂ ω + X₃ ω = c := by
  classical
  obtain ⟨μ, c, hm₁, hm₂, hm₃, hsupp⟩ := h
  let Ω : Type := {t : ℕ × ℕ × ℕ // t ∈ μ.support}
  let _ : MeasurableSpace Ω := ⊤
  let ν : PMF Ω := ⟨fun t ↦ μ t.1,
    (hasSum_subtype_iff_of_support_subset (f := μ) (s := μ.support) Subset.rfl).2 μ.hasSum_coe_one⟩
  have hν_map : ν.map Subtype.val = μ := by
    ext t; rw [PMF.map_apply]
    by_cases ht : t ∈ μ.support
    · rw [tsum_eq_single (⟨t, ht⟩ : Ω)]; · simp; rfl
      · rintro ⟨x, _⟩ hne; simp [show t ≠ x from fun h ↦ hne (Subtype.ext h.symm)]
    · rw [tsum_congr (g := fun _ : Ω ↦ (0 : ℝ≥0∞))
        fun x ↦ by simp [show t ≠ x.1 from fun h ↦ ht (h ▸ x.2)], tsum_zero]
      exact ((μ.apply_eq_zero_iff t).2 ht).symm
  refine ⟨Ω, inferInstance, ν.toMeasure, PMF.toMeasure.isProbabilityMeasure ν,
    fun ω ↦ ω.1.1, fun ω ↦ ω.1.2.1, fun ω ↦ ω.1.2.2, c,
    measurable_from_top, measurable_from_top, measurable_from_top, ?_, ?_, ?_,
    fun ω ↦ hsupp ω.1 ω.2⟩
  · rw [PMF.toMeasure_map _ ν measurable_from_top, show ν.map (fun ω : Ω ↦ ω.1.1) =
      (ν.map Subtype.val).map Prod.fst by rw [PMF.map_comp]; rfl, hν_map, hm₁]
  · rw [PMF.toMeasure_map _ ν measurable_from_top, show ν.map (fun ω : Ω ↦ ω.1.2.1) =
      (ν.map Subtype.val).map (fun t ↦ t.2.1) by rw [PMF.map_comp]; rfl, hν_map, hm₂]
  · rw [PMF.toMeasure_map _ ν measurable_from_top, show ν.map (fun ω : Ω ↦ ω.1.2.2) =
      (ν.map Subtype.val).map (fun t ↦ t.2.2) by rw [PMF.map_comp]; rfl, hν_map, hm₃]

/-- Compatibility of `π₁, π₂, π₃ : PMF ℕ` is equivalent to the existence of a probability space
`(Ω, P)` and measurable random variables `X₁, X₂, X₃ : Ω → ℕ` with laws `π₁, π₂, π₃` summing to a
constant `c` almost surely. -/
theorem areCompatible_iff_exists_rv_ae (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X₁ X₂ X₃ : Ω → ℕ) (c : ℕ), Measurable X₁ ∧ Measurable X₂ ∧ Measurable X₃ ∧
          P.map X₁ = π₁.toMeasure ∧ P.map X₂ = π₂.toMeasure ∧ P.map X₃ = π₃.toMeasure ∧
          ∀ᵐ ω ∂P, X₁ ω + X₂ ω + X₃ ω = c := by
  constructor
  · intro h
    obtain ⟨Ω, mΩ, P, hP, X₁, X₂, X₃, c, hX₁, hX₂, hX₃, hp₁, hp₂, hp₃, hc⟩ :=
      exists_rv_of_areCompatible h
    exact ⟨Ω, mΩ, P, hP, X₁, X₂, X₃, c, hX₁, hX₂, hX₃, hp₁, hp₂, hp₃, ae_of_all _ hc⟩
  · rintro ⟨Ω, _, P, hP, X₁, X₂, X₃, c, hX₁, hX₂, hX₃, hp₁, hp₂, hp₃, hae⟩
    let X : Ω → ℕ × ℕ × ℕ := fun ω ↦ (X₁ ω, X₂ ω, X₃ ω)
    have hX : Measurable X := hX₁.prodMk (hX₂.prodMk hX₃)
    have hPX : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
    let μ : PMF (ℕ × ℕ × ℕ) := (P.map X).toPMF
    have hm2 : Measurable (fun t : ℕ × ℕ × ℕ ↦ t.2.1) := measurable_fst.comp measurable_snd
    have hm3 : Measurable (fun t : ℕ × ℕ × ℕ ↦ t.2.2) := measurable_snd.comp measurable_snd
    refine ⟨μ, c, ?_, ?_, ?_, fun t ht ↦ ?_⟩
    · rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map (fun t : ℕ × ℕ × ℕ ↦ t.1) μ measurable_fst,
        Measure.toPMF_toMeasure, Measure.map_map measurable_fst hX]; exact hp₁
    · rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map (fun t : ℕ × ℕ × ℕ ↦ t.2.1) μ hm2,
        Measure.toPMF_toMeasure, Measure.map_map hm2 hX]; exact hp₂
    · rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map (fun t : ℕ × ℕ × ℕ ↦ t.2.2) μ hm3,
        Measure.toPMF_toMeasure, Measure.map_map hm3 hX]; exact hp₃
    · by_contra htne
      have hsub : X ⁻¹' {t} ⊆ {ω : Ω | X₁ ω + X₂ ω + X₃ ω ≠ c} := fun ω hω heq ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, X] at hω; exact htne (hω ▸ heq)
      have hμ0 : μ t = 0 := by
        rw [Measure.toPMF_apply, Measure.map_apply hX (measurableSet_singleton t),
          measure_mono_null hsub (ae_iff.1 hae)]
      exact (μ.mem_support_iff t).1 ht hμ0

/-- Compatibility of `π₁, π₂, π₃ : PMF ℕ` is equivalent to the existence of a probability space
`(Ω, P)` and everywhere-summing random variables `X₁, X₂, X₃ : Ω → ℕ` with laws `π₁, π₂, π₃`. -/
theorem areCompatible_iff_exists_rv (π₁ π₂ π₃ : PMF ℕ) :
    AreCompatible π₁ π₂ π₃ ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X₁ X₂ X₃ : Ω → ℕ) (c : ℕ),
          Measurable X₁ ∧ Measurable X₂ ∧ Measurable X₃ ∧
          P.map X₁ = π₁.toMeasure ∧ P.map X₂ = π₂.toMeasure ∧ P.map X₃ = π₃.toMeasure ∧
          ∀ ω : Ω, X₁ ω + X₂ ω + X₃ ω = c :=
  ⟨exists_rv_of_areCompatible,
    fun ⟨Ω, mΩ, P, hP, X₁, X₂, X₃, c, hX₁, hX₂, hX₃, hp₁, hp₂, hp₃, hc⟩ ↦
      (areCompatible_iff_exists_rv_ae π₁ π₂ π₃).2
        ⟨Ω, mΩ, P, hP, X₁, X₂, X₃, c, hX₁, hX₂, hX₃, hp₁, hp₂, hp₃, ae_of_all _ hc⟩⟩

/-- In any coupling witnessing compatibility of distributions supported below `p`, the constant
sum `c` equals the sum of their expectations. -/
theorem eq_pmfExpectNat_add_of_areCompatible {p : ℕ} {π₁ π₂ π₃ : PMF ℕ}
    (h₁ : IsSupportedBelow p π₁) (h₂ : IsSupportedBelow p π₂) (h₃ : IsSupportedBelow p π₃)
    {μ : PMF (ℕ × ℕ × ℕ)} {c : ℕ}
    (hm₁ : μ.map (fun t ↦ t.1) = π₁) (hm₂ : μ.map (fun t ↦ t.2.1) = π₂)
    (hm₃ : μ.map (fun t ↦ t.2.2) = π₃) (hc : ∀ t ∈ μ.support, t.1 + t.2.1 + t.2.2 = c) :
    (c : ℝ) = pmfExpectNat π₁ + pmfExpectNat π₂ + pmfExpectNat π₃ := by
  classical
  let S : Finset (ℕ × ℕ × ℕ) := Finset.range p ×ˢ Finset.range p ×ˢ Finset.range p
  have hS_zero : ∀ t ∉ S, μ t = 0 := fun t ht ↦ by
    by_contra hne; have hmem : t ∈ μ.support := (μ.mem_support_iff t).2 hne
    exact ht (Finset.mem_product.2 ⟨Finset.mem_range.2 (isSupportedBelow_iff_support_subset.1 h₁
      t.1 (hm₁ ▸ (PMF.mem_support_map_iff _ μ t.1).2 ⟨t, hmem, rfl⟩)),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (isSupportedBelow_iff_support_subset.1 h₂
        t.2.1 (hm₂ ▸ (PMF.mem_support_map_iff _ μ t.2.1).2 ⟨t, hmem, rfl⟩)),
        Finset.mem_range.2 (isSupportedBelow_iff_support_subset.1 h₃ t.2.2
          (hm₃ ▸ (PMF.mem_support_map_iff _ μ t.2.2).2 ⟨t, hmem, rfl⟩))⟩⟩)
  have hS_sum : ∑ t ∈ S, (μ t).toReal = 1 := by
    have h1 : ∑ t ∈ S, μ t = 1 := (tsum_eq_sum hS_zero).symm.trans μ.tsum_coe
    rw [← ENNReal.toReal_sum fun t _ ↦ μ.apply_ne_top t, h1, ENNReal.toReal_one]
  have hm_sum : ∀ (proj : ℕ × ℕ × ℕ → ℕ) (π : PMF ℕ),
      IsSupportedBelow p π → μ.map proj = π → (∀ t ∈ S, proj t ∈ Finset.range p) →
      pmfExpectNat π = ∑ t ∈ S, (μ t).toReal * (proj t : ℝ) := by
    intro proj π hπ hmap hproj; rw [pmfExpectNat_eq_sum_range hπ]
    have hpt : ∀ k : ℕ, (π k).toReal = ∑ t ∈ S, if k = proj t then (μ t).toReal else 0 := fun k ↦ by
      have hk : π k = ∑ t ∈ S, if k = proj t then μ t else 0 := by
        rw [← hmap, PMF.map_apply]
        have h1 : (∑' t : ℕ × ℕ × ℕ, @ite ℝ≥0∞ (k = proj t)
            (Classical.propDecidable _) (μ t) 0) =
            ∑ t ∈ S, @ite ℝ≥0∞ (k = proj t) (Classical.propDecidable _) (μ t) 0 :=
          tsum_eq_sum fun t ht ↦ by rw [hS_zero t ht, ite_self]
        exact h1.trans (Finset.sum_congr rfl fun t _ ↦ by congr 1)
      rw [hk, ENNReal.toReal_sum fun t _ ↦ by split_ifs <;> [exact μ.apply_ne_top t; simp]]
      exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
    simp_rw [hpt, Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [Finset.sum_ite_eq']; simp [hproj t ht]
  rw [hm_sum (fun t ↦ t.1) π₁ h₁ hm₁ (fun t ht ↦ (Finset.mem_product.1 ht).1),
    hm_sum (fun t ↦ t.2.1) π₂ h₂ hm₂ (fun t ht ↦
      (Finset.mem_product.1 (Finset.mem_product.1 ht).2).1),
    hm_sum (fun t ↦ t.2.2) π₃ h₃ hm₃ (fun t ht ↦
      (Finset.mem_product.1 (Finset.mem_product.1 ht).2).2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum_c : ∑ t ∈ S, ((μ t).toReal * (t.1 : ℝ) + (μ t).toReal * (t.2.1 : ℝ) +
      (μ t).toReal * (t.2.2 : ℝ)) = ∑ t ∈ S, (μ t).toReal * (c : ℝ) :=
    Finset.sum_congr rfl fun t _ ↦ by
      by_cases hμt : μ t = 0; · simp [hμt]
      · have htc : (t.1 : ℝ) + (t.2.1 : ℝ) + (t.2.2 : ℝ) = (c : ℝ) := by
          exact_mod_cast hc t ((μ.mem_support_iff t).2 hμt)
        rw [← mul_add, ← mul_add, htc]
  rw [hsum_c, ← Finset.sum_mul, hS_sum, one_mul]

/-- Embed a `PMF (Fin p)` into `PMF ℕ` via `Fin.val`. -/
def finPMFToNat {p : ℕ} (π : PMF (Fin p)) : PMF ℕ := π.map Fin.val

/-- Definitional unfolding of `finPMFToNat`. -/
lemma finPMFToNat_def {p : ℕ} (π : PMF (Fin p)) : finPMFToNat π = π.map Fin.val := rfl

/-- `finPMFToNat π` is supported strictly below `p`. -/
lemma isSupportedBelow_finPMFToNat {p : ℕ} (π : PMF (Fin p)) :
    IsSupportedBelow p (finPMFToNat π) := fun n hn ↦ by
  rw [finPMFToNat_def, PMF.map_apply, tsum_congr (g := fun _ : Fin p ↦ (0 : ℝ≥0∞))
    fun j ↦ by simp [show n ≠ (j : ℕ) by omega], tsum_zero]

/-- Pointwise evaluation of `finPMFToNat π` at `j.1`. -/
@[simp] lemma finPMFToNat_apply_val {p : ℕ} (π : PMF (Fin p)) (j : Fin p) :
    finPMFToNat π j.1 = π j := by
  rw [finPMFToNat_def, PMF.map_apply, tsum_eq_single j]; · simp
  · intro k hk; simp [show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]

/-- Pointwise evaluation of `finPMFToNat π` at `n < p`. -/
lemma finPMFToNat_apply_lt {p : ℕ} (π : PMF (Fin p)) {n : ℕ} (hn : n < p) :
    finPMFToNat π n = π ⟨n, hn⟩ := finPMFToNat_apply_val π ⟨n, hn⟩

/-- Pointwise vanishing of `finPMFToNat π` at `n ≥ p`. -/
lemma finPMFToNat_apply_of_ge {p : ℕ} (π : PMF (Fin p)) {n : ℕ} (hn : p ≤ n) :
    finPMFToNat π n = 0 := isSupportedBelow_finPMFToNat π n hn

/-- `finPMFToNat` is injective on `PMF (Fin p)`. -/
lemma finPMFToNat_injective (p : ℕ) : Function.Injective (@finPMFToNat p) := fun _ _ h ↦ by
  ext j; simpa using congrArg (fun f : PMF ℕ ↦ f j.1) h

/-- Equality of `finPMFToNat` images is equivalent to equality in `PMF (Fin p)`. -/
@[simp] lemma finPMFToNat_inj {p : ℕ} {π₁ π₂ : PMF (Fin p)} :
    finPMFToNat π₁ = finPMFToNat π₂ ↔ π₁ = π₂ := (finPMFToNat_injective p).eq_iff

/-- If `IsSupportedBelow p π`, the values `π j.1` for `j : Fin p` sum to `1`. -/
lemma sum_fin_eq_one_of_isSupportedBelow {p : ℕ} {π : PMF ℕ}
    (hπ : IsSupportedBelow p π) : ∑ j : Fin p, π j.1 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ π k) p]; exact sum_range_eq_one_of_isSupportedBelow hπ

/-- Restrict a `PMF ℕ` supported below `p` to a `PMF (Fin p)`. -/
def natPMFToFin {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) : PMF (Fin p) :=
  PMF.ofFintype (fun j : Fin p ↦ π j.1) (sum_fin_eq_one_of_isSupportedBelow hπ)

/-- Definitional unfolding of `natPMFToFin`. -/
lemma natPMFToFin_def {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) :
    natPMFToFin π hπ =
      PMF.ofFintype (fun j : Fin p ↦ π j.1) (sum_fin_eq_one_of_isSupportedBelow hπ) := rfl

/-- Pointwise evaluation of `natPMFToFin`. -/
@[simp] lemma natPMFToFin_apply {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) (j : Fin p) :
    natPMFToFin π hπ j = π j.1 := rfl

/-- Right inverse identity for `finPMFToNat` and `natPMFToFin`. -/
@[simp] lemma finPMFToNat_natPMFToFin {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) :
    finPMFToNat (natPMFToFin π hπ) = π := by
  ext n; by_cases hn : n < p
  · simpa using finPMFToNat_apply_lt (natPMFToFin π hπ) hn
  · rw [finPMFToNat_apply_of_ge _ (Nat.le_of_not_lt hn), hπ.apply_eq_zero (Nat.le_of_not_lt hn)]

/-- Left inverse identity for `natPMFToFin` and `finPMFToNat`. -/
@[simp] lemma natPMFToFin_finPMFToNat {p : ℕ} (π : PMF (Fin p)) :
    natPMFToFin (finPMFToNat π) (isSupportedBelow_finPMFToNat π) = π := by ext j; simp

/-- Expected value `∑ j : Fin p, (π j).toReal * j` of a distribution `π : PMF (Fin p)`. -/
noncomputable def pmfExpectFin {p : ℕ} (π : PMF (Fin p)) : ℝ :=
  ∑ j : Fin p, (π j).toReal * (j.1 : ℝ)

/-- Definitional unfolding of `pmfExpectFin`. -/
lemma pmfExpectFin_def {p : ℕ} (π : PMF (Fin p)) :
    pmfExpectFin π = ∑ j : Fin p, (π j).toReal * (j.1 : ℝ) := rfl

/-- `pmfExpectNat` agrees with `pmfExpectFin` along `finPMFToNat`. -/
@[simp] lemma pmfExpectNat_finPMFToNat {p : ℕ} (π : PMF (Fin p)) :
    pmfExpectNat (finPMFToNat π) = pmfExpectFin π := by
  rw [pmfExpectNat_eq_sum_range (isSupportedBelow_finPMFToNat π), pmfExpectFin_def,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (finPMFToNat π k).toReal * (k : ℝ)) p]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [finPMFToNat_apply_val]

/-- `pmfExpectFin` agrees with `pmfExpectNat` along `natPMFToFin`. -/
@[simp] lemma pmfExpectFin_natPMFToFin {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) :
    pmfExpectFin (natPMFToFin π hπ) = pmfExpectNat π := by
  rw [← pmfExpectNat_finPMFToNat, finPMFToNat_natPMFToFin]

/-- `pmfExpectFin π` is nonnegative. -/
lemma pmfExpectFin_nonneg {p : ℕ} (π : PMF (Fin p)) : 0 ≤ pmfExpectFin π :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j.1)

/-- `pmfExpectFin π` is at most `(p : ℝ) - 1`. -/
lemma pmfExpectFin_le {p : ℕ} (hp : 1 ≤ p) (π : PMF (Fin p)) : pmfExpectFin π ≤ (p : ℝ) - 1 := by
  rw [pmfExpectFin_def]
  calc ∑ j : Fin p, (π j).toReal * (j.1 : ℝ)
      ≤ ∑ j : Fin p, (π j).toReal * ((p : ℝ) - 1) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by
          have hj : (j.1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_pred_of_lt j.2)
          rwa [Nat.cast_sub hp, Nat.cast_one] at hj) ENNReal.toReal_nonneg
    _ = (p : ℝ) - 1 := by rw [← Finset.sum_mul, π.sum_toReal_eq_one, one_mul]

/-- Expectation of a point mass `PMF.pure j` on `Fin p` is `(j.1 : ℝ)`. -/
@[simp] lemma pmfExpectFin_pure {p : ℕ} (j : Fin p) : pmfExpectFin (PMF.pure j) = (j.1 : ℝ) := by
  rw [← pmfExpectNat_finPMFToNat, finPMFToNat_def, PMF.pure_map, pmfExpectNat_pure]

/-- A discrete distribution `π : PMF (Fin p)` is *decreasing* if `π` is antitone. -/
def IsDecreasingFinPMF {p : ℕ} (π : PMF (Fin p)) : Prop := Antitone π

/-- Definitional unfolding of `IsDecreasingFinPMF`. -/
lemma isDecreasingFinPMF_def {p : ℕ} (π : PMF (Fin p)) :
    IsDecreasingFinPMF π ↔ Antitone π := Iff.rfl

/-- Characterization of `IsDecreasingFinPMF`. -/
@[simp, grind =] lemma isDecreasingFinPMF_iff {p : ℕ} (π : PMF (Fin p)) :
    IsDecreasingFinPMF π ↔ ∀ ⦃i j : Fin p⦄, i ≤ j → π j ≤ π i := Iff.rfl

/-- A decreasing `PMF (Fin p)` has antitone real probabilities `j ↦ (π j).toReal`. -/
lemma IsDecreasingFinPMF.toReal_antitone {p : ℕ} {π : PMF (Fin p)} (h : IsDecreasingFinPMF π) :
    Antitone (fun j ↦ (π j).toReal) := fun _ _ hij ↦ ENNReal.toReal_mono (π.apply_ne_top _) (h hij)

/-- Embedding into `PMF ℕ` preserves and reflects the decreasing property. -/
lemma isDecreasingPMF_finPMFToNat_iff {p : ℕ} (π : PMF (Fin p)) :
    IsDecreasingPMF (finPMFToNat π) ↔ IsDecreasingFinPMF π :=
  ⟨fun h _ _ hij ↦ by simpa only [finPMFToNat_apply_val] using h hij, fun h _ n hmn ↦ by
    by_cases hn : n < p
    · rw [finPMFToNat_apply_lt π (lt_of_le_of_lt hmn hn), finPMFToNat_apply_lt π hn]; exact h hmn
    · rw [finPMFToNat_apply_of_ge π (Nat.le_of_not_lt hn)]; exact zero_le⟩

/-- Restricting a decreasing `PMF ℕ` supported below `p` preserves the decreasing property. -/
lemma isDecreasingFinPMF_natPMFToFin_iff {p : ℕ} (π : PMF ℕ) (hπ : IsSupportedBelow p π) :
    IsDecreasingFinPMF (natPMFToFin π hπ) ↔ IsDecreasingPMF π := by
  rw [← isDecreasingPMF_finPMFToNat_iff, finPMFToNat_natPMFToFin]

/-- Three distributions `π₁, π₂, π₃ : PMF (Fin p)` are *compatible* if there exist a joint
coupling `μ : PMF (Fin p × Fin p × Fin p)` with marginals `π₁, π₂, π₃` and `c : ℕ` such that
`(t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c` on `μ.support`. -/
def AreCompatibleFin {p : ℕ} (π₁ π₂ π₃ : PMF (Fin p)) : Prop :=
  ∃ (μ : PMF (Fin p × Fin p × Fin p)) (c : ℕ),
    μ.map (fun t ↦ t.1) = π₁ ∧ μ.map (fun t ↦ t.2.1) = π₂ ∧ μ.map (fun t ↦ t.2.2) = π₃ ∧
    ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c

/-- Definitional unfolding of `AreCompatibleFin`. -/
lemma areCompatibleFin_def {p : ℕ} (π₁ π₂ π₃ : PMF (Fin p)) :
    AreCompatibleFin π₁ π₂ π₃ ↔ ∃ (μ : PMF (Fin p × Fin p × Fin p)) (c : ℕ),
      μ.map (fun t ↦ t.1) = π₁ ∧ μ.map (fun t ↦ t.2.1) = π₂ ∧ μ.map (fun t ↦ t.2.2) = π₃ ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c := Iff.rfl

/-- Compatibility on `Fin p` is equivalent to compatibility of the `ℕ`-embedded distributions. -/
theorem areCompatibleFin_iff_areCompatible {p : ℕ} (π₁ π₂ π₃ : PMF (Fin p)) :
    AreCompatibleFin π₁ π₂ π₃ ↔
      AreCompatible (finPMFToNat π₁) (finPMFToNat π₂) (finPMFToNat π₃) := by
  classical
  let embed : Fin p × Fin p × Fin p → ℕ × ℕ × ℕ := fun t ↦ (t.1.1, t.2.1.1, t.2.2.1)
  have hembed_inj : Function.Injective embed := fun a b hab ↦ by
    rcases Prod.mk.inj hab with ⟨h1, hab'⟩; rcases Prod.mk.inj hab' with ⟨h2, h3⟩
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  constructor
  · rintro ⟨μ, c, hm₁, hm₂, hm₃, hc⟩
    refine ⟨μ.map embed, c, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t : Fin p × Fin p × Fin p ↦ t.1) = _
      rw [← PMF.map_comp, hm₁]; rfl
    · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t : Fin p × Fin p × Fin p ↦ t.2.1) = _
      rw [← PMF.map_comp, hm₂]; rfl
    · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t : Fin p × Fin p × Fin p ↦ t.2.2) = _
      rw [← PMF.map_comp, hm₃]; rfl
    · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff embed μ x).1 hx; exact hc t ht
  · rintro ⟨μ, c, hm₁, hm₂, hm₃, hc⟩
    have hlt : ∀ t ∈ μ.support, t.1 < p ∧ t.2.1 < p ∧ t.2.2 < p := fun t ht ↦
      ⟨isSupportedBelow_iff_support_subset.1 (isSupportedBelow_finPMFToNat π₁) _
        (hm₁ ▸ (PMF.mem_support_map_iff (fun u : ℕ × ℕ × ℕ ↦ u.1) μ t.1).2 ⟨t, ht, rfl⟩),
      isSupportedBelow_iff_support_subset.1 (isSupportedBelow_finPMFToNat π₂) _
        (hm₂ ▸ (PMF.mem_support_map_iff (fun u : ℕ × ℕ × ℕ ↦ u.2.1) μ t.2.1).2 ⟨t, ht, rfl⟩),
      isSupportedBelow_iff_support_subset.1 (isSupportedBelow_finPMFToNat π₃) _
        (hm₃ ▸ (PMF.mem_support_map_iff (fun u : ℕ × ℕ × ℕ ↦ u.2.2) μ t.2.2).2 ⟨t, ht, rfl⟩)⟩
    let S : Finset (ℕ × ℕ × ℕ) := Finset.range p ×ˢ Finset.range p ×ˢ Finset.range p
    have hsum : ∑ t : Fin p × Fin p × Fin p, μ (embed t) = 1 := by
      have hbij : ∑ t : Fin p × Fin p × Fin p, μ (embed t) = ∑ x ∈ S, μ x := by
        refine Finset.sum_bij (fun t _ ↦ embed t)
          (fun t _ ↦ Finset.mem_product.2 ⟨Finset.mem_range.2 t.1.2, Finset.mem_product.2
            ⟨Finset.mem_range.2 t.2.1.2, Finset.mem_range.2 t.2.2.2⟩⟩)
          (fun _ _ _ _ h ↦ hembed_inj h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        rcases Finset.mem_product.1 hx with ⟨hx1, hx23⟩
        rcases Finset.mem_product.1 hx23 with ⟨hx2, hx3⟩
        exact ⟨(⟨x.1, Finset.mem_range.1 hx1⟩, ⟨x.2.1, Finset.mem_range.1 hx2⟩,
          ⟨x.2.2, Finset.mem_range.1 hx3⟩), Finset.mem_univ _, rfl⟩
      exact hbij.trans ((tsum_eq_sum fun x hx ↦ by
        by_contra hne; obtain ⟨hx1, hx2, hx3⟩ := hlt x ((μ.mem_support_iff x).2 hne)
        exact hx (Finset.mem_product.2 ⟨Finset.mem_range.2 hx1,
          Finset.mem_product.2 ⟨Finset.mem_range.2 hx2, Finset.mem_range.2 hx3⟩⟩)).symm.trans
        μ.tsum_coe)
    let μFin : PMF (Fin p × Fin p × Fin p) := PMF.ofFintype (fun t ↦ μ (embed t)) hsum
    have hμFin_map : μFin.map embed = μ := by
      ext x; rw [PMF.map_apply]
      by_cases hx : x ∈ μ.support
      · obtain ⟨hx1, hx2, hx3⟩ := hlt x hx
        rw [tsum_eq_single (⟨⟨x.1, hx1⟩, ⟨x.2.1, hx2⟩, ⟨x.2.2, hx3⟩⟩ : Fin p × Fin p × Fin p)]
        · simp [μFin, embed]
        · intro t ht; simp [show x ≠ embed t from fun h ↦ ht (hembed_inj h.symm)]
      · rw [tsum_congr (g := fun _ : Fin p × Fin p × Fin p ↦ (0 : ℝ≥0∞)) fun t ↦ by
          by_cases hxt : x = embed t
          · subst hxt; simp [(μ.apply_eq_zero_iff (embed t)).2 hx, μFin]
          · simp [hxt], tsum_zero]
        exact ((μ.apply_eq_zero_iff x).2 hx).symm
    refine ⟨μFin, c, ?_, ?_, ?_, fun t ht ↦
      hc (embed t) ((μ.mem_support_iff (embed t)).2 ((μFin.mem_support_iff t).1 ht))⟩
    · rw [← finPMFToNat_inj, finPMFToNat_def, PMF.map_comp,
        show Fin.val ∘ (fun t : Fin p × Fin p × Fin p ↦ t.1) =
          (fun x : ℕ × ℕ × ℕ ↦ x.1) ∘ embed from rfl, ← PMF.map_comp, hμFin_map, hm₁]
    · rw [← finPMFToNat_inj, finPMFToNat_def, PMF.map_comp,
        show Fin.val ∘ (fun t : Fin p × Fin p × Fin p ↦ t.2.1) =
          (fun x : ℕ × ℕ × ℕ ↦ x.2.1) ∘ embed from rfl, ← PMF.map_comp, hμFin_map, hm₂]
    · rw [← finPMFToNat_inj, finPMFToNat_def, PMF.map_comp,
        show Fin.val ∘ (fun t : Fin p × Fin p × Fin p ↦ t.2.2) =
          (fun x : ℕ × ℕ × ℕ ↦ x.2.2) ∘ embed from rfl, ← PMF.map_comp, hμFin_map, hm₃]

/-- Symmetry of `AreCompatibleFin` in the first two arguments. -/
theorem AreCompatibleFin.symm₁₂ {p : ℕ} {π₁ π₂ π₃ : PMF (Fin p)} (h : AreCompatibleFin π₁ π₂ π₃) :
    AreCompatibleFin π₂ π₁ π₃ :=
  (areCompatibleFin_iff_areCompatible _ _ _).2
    ((areCompatibleFin_iff_areCompatible _ _ _).1 h).symm₁₂

/-- Symmetry of `AreCompatibleFin` in the last two arguments. -/
theorem AreCompatibleFin.symm₂₃ {p : ℕ} {π₁ π₂ π₃ : PMF (Fin p)} (h : AreCompatibleFin π₁ π₂ π₃) :
    AreCompatibleFin π₁ π₃ π₂ :=
  (areCompatibleFin_iff_areCompatible _ _ _).2
    ((areCompatibleFin_iff_areCompatible _ _ _).1 h).symm₂₃

/-- Symmetry of `AreCompatibleFin` in the first and third arguments. -/
theorem AreCompatibleFin.symm₁₃ {p : ℕ} {π₁ π₂ π₃ : PMF (Fin p)} (h : AreCompatibleFin π₁ π₂ π₃) :
    AreCompatibleFin π₃ π₂ π₁ :=
  (areCompatibleFin_iff_areCompatible _ _ _).2
    ((areCompatibleFin_iff_areCompatible _ _ _).1 h).symm₁₃

/-- In any coupling witnessing `AreCompatibleFin π₁ π₂ π₃`, the constant `c` equals the sum of
the expectations of `π₁`, `π₂`, and `π₃`. -/
theorem eq_pmfExpectFin_add_of_areCompatibleFin {p : ℕ} {π₁ π₂ π₃ : PMF (Fin p)}
    {μ : PMF (Fin p × Fin p × Fin p)} {c : ℕ}
    (hm₁ : μ.map (fun t ↦ t.1) = π₁) (hm₂ : μ.map (fun t ↦ t.2.1) = π₂)
    (hm₃ : μ.map (fun t ↦ t.2.2) = π₃)
    (hc : ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c) :
    (c : ℝ) = pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ := by
  let embed : Fin p × Fin p × Fin p → ℕ × ℕ × ℕ := fun t ↦ (t.1.1, t.2.1.1, t.2.2.1)
  rw [← pmfExpectNat_finPMFToNat π₁, ← pmfExpectNat_finPMFToNat π₂, ← pmfExpectNat_finPMFToNat π₃]
  refine eq_pmfExpectNat_add_of_areCompatible (isSupportedBelow_finPMFToNat π₁)
    (isSupportedBelow_finPMFToNat π₂) (isSupportedBelow_finPMFToNat π₃)
    (μ := μ.map embed) ?_ ?_ ?_ fun x hx ↦ ?_
  · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t ↦ t.1) = finPMFToNat π₁
    rw [← PMF.map_comp, hm₁]; rfl
  · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t ↦ t.2.1) = finPMFToNat π₂
    rw [← PMF.map_comp, hm₂]; rfl
  · rw [PMF.map_comp]; change μ.map (Fin.val ∘ fun t ↦ t.2.2) = finPMFToNat π₃
    rw [← PMF.map_comp, hm₃]; rfl
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff embed μ x).1 hx; exact hc t ht

end Distributions

/-! ### Part C: Entropy, `Delta_p`, `Delta'_p`, `theta_p`, and `psi_rho` -/

section EntropyAndOptimizer

/-- Real-valued Shannon entropy `\eta(\pi)` of a probability mass function on a finite type `S`. -/
noncomputable def pmfEntropy {S : Type*} [Fintype S] (π : PMF S) : ℝ :=
  InformationTheory.pmfShannonEntropyReal π

/-- Definitional unfolding of `pmfEntropy`. -/
lemma pmfEntropy_def {S : Type*} [Fintype S] (π : PMF S) :
    pmfEntropy π = InformationTheory.pmfShannonEntropyReal π := rfl

/-- Explicit negated sum formula `\eta(\pi) = - \sum_{i \in S} \pi(i) \log \pi(i)`. -/
theorem pmfEntropy_eq_neg_sum {S : Type*} [Fintype S] (π : PMF S) :
    pmfEntropy π = - ∑ i : S, (π i).toReal * Real.log (π i).toReal := by
  rw [pmfEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.negMulLog, neg_mul]

/-- `pmfEntropy π` is nonnegative. -/
lemma pmfEntropy_nonneg {S : Type*} [Fintype S] (π : PMF S) : 0 ≤ pmfEntropy π :=
  InformationTheory.pmfShannonEntropyReal_nonneg π

/-- `pmfEntropy π` is at most `Real.log (Fintype.card S)`. -/
lemma pmfEntropy_le_log_card {S : Type*} [Fintype S] (π : PMF S) :
    pmfEntropy π ≤ Real.log (Fintype.card S) :=
  InformationTheory.pmfShannonEntropyReal_le_log_card π

/-- Entropy of a point mass `PMF.pure a` vanishes. -/
@[simp] lemma pmfEntropy_pure {S : Type*} [Fintype S] (a : S) : pmfEntropy (PMF.pure a) = 0 :=
  InformationTheory.pmfShannonEntropyReal_pure a

/-- Entropy vanishes if and only if the distribution is a point mass. -/
lemma pmfEntropy_eq_zero_iff {S : Type*} [Fintype S] (π : PMF S) :
    pmfEntropy π = 0 ↔ ∃ a : S, π = PMF.pure a :=
  InformationTheory.pmfShannonEntropyReal_eq_zero_iff π

/-- Entropy attains `Real.log (Fintype.card S)` if and only if `π = PMF.uniformFintype S`. -/
lemma pmfEntropy_eq_log_card_iff {S : Type*} [Fintype S] [Nonempty S] (π : PMF S) :
    pmfEntropy π = Real.log (Fintype.card S) ↔ π = PMF.uniformFintype S :=
  InformationTheory.pmfShannonEntropyReal_eq_log_card_iff π

/-- The set `\Delta_p` of distributions `π` on `Fin p` such that three variables distributed
according to `π` can be coupled to sum identically to `p - 1`. -/
def deltaSet (p : ℕ) : Set (PMF (Fin p)) :=
  {π : PMF (Fin p) | ∃ μ : PMF (Fin p × Fin p × Fin p),
    μ.map (fun t ↦ t.1) = π ∧ μ.map (fun t ↦ t.2.1) = π ∧ μ.map (fun t ↦ t.2.2) = π ∧
    ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1}

/-- Definitional unfolding of `deltaSet`. -/
lemma deltaSet_def (p : ℕ) :
    deltaSet p = {π : PMF (Fin p) | ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = π ∧ μ.map (fun t ↦ t.2.1) = π ∧ μ.map (fun t ↦ t.2.2) = π ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1} := rfl

/-- Membership characterization for `deltaSet p`. -/
@[simp, grind =] lemma mem_deltaSet_iff (p : ℕ) (π : PMF (Fin p)) :
    π ∈ deltaSet p ↔ ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = π ∧ μ.map (fun t ↦ t.2.1) = π ∧ μ.map (fun t ↦ t.2.2) = π ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1 := Iff.rfl

private lemma deltaSet_nonempty_of_triple {p : ℕ} (a b c : Fin p)
    (hsum : (a : ℕ) + (b : ℕ) + (c : ℕ) = p - 1) : (deltaSet p).Nonempty := by
  let f : Fin 3 → Fin p × Fin p × Fin p := fun i ↦ match i with
    | 0 => (a, b, c) | 1 => (b, c, a) | 2 => (c, a, b)
  let μ : PMF (Fin p × Fin p × Fin p) := (PMF.uniformFintype (Fin 3)).map f
  have hmarg : ∀ (proj : Fin p × Fin p × Fin p → Fin p),
      (proj (a, b, c) = a ∧ proj (b, c, a) = b ∧ proj (c, a, b) = c) ∨
      (proj (a, b, c) = b ∧ proj (b, c, a) = c ∧ proj (c, a, b) = a) ∨
      (proj (a, b, c) = c ∧ proj (b, c, a) = a ∧ proj (c, a, b) = b) →
      ∀ x : Fin p, μ.map proj x =
        (if x = a then (3 : ℝ≥0∞)⁻¹ else 0) + (if x = b then (3 : ℝ≥0∞)⁻¹ else 0) +
        (if x = c then (3 : ℝ≥0∞)⁻¹ else 0) := fun proj hcase x ↦ by
    have hsub : μ.map proj x =
        ∑ i : Fin 3, (if x = proj (f i) then (3 : ℝ≥0∞)⁻¹ else 0) := by
      rw [show μ.map proj = (PMF.uniformFintype (Fin 3)).map (proj ∘ f) from
        PMF.map_comp f (PMF.uniformFintype (Fin 3)) proj, PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [PMF.uniformFintype_apply]
    rw [hsub, Fin.sum_univ_three]
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      dsimp [f] <;> rw [h0, h1, h2] <;> ac_rfl
  refine ⟨μ.map (fun t ↦ t.1), μ, rfl, ?_, ?_, fun t ht ↦ ?_⟩
  · ext x; rw [hmarg (fun t ↦ t.2.1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) x,
      hmarg (fun t ↦ t.1) (Or.inl ⟨rfl, rfl, rfl⟩) x]
  · ext x; rw [hmarg (fun t ↦ t.2.2) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) x,
      hmarg (fun t ↦ t.1) (Or.inl ⟨rfl, rfl, rfl⟩) x]
  · rw [PMF.support_map, PMF.support_uniformFintype, Set.image_univ] at ht
    rcases ht with ⟨i, rfl⟩; fin_cases i <;> dsimp [f] <;> omega

/-- For every `p ≥ 1`, `deltaSet p` is nonempty. -/
theorem deltaSet_nonempty {p : ℕ} (hp : 1 ≤ p) : (deltaSet p).Nonempty := by
  let q : ℕ := (p - 1) / 3; let r : ℕ := (p - 1) % 3
  have hdiv : 3 * q + r = p - 1 := Nat.div_add_mod (p - 1) 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · exact deltaSet_nonempty_of_triple ⟨q, by omega⟩ ⟨q, by omega⟩ ⟨q, by omega⟩ (by simp; omega)
  · exact deltaSet_nonempty_of_triple ⟨q + 1, by omega⟩ ⟨q, by omega⟩ ⟨q, by omega⟩ (by simp; omega)
  · exact deltaSet_nonempty_of_triple
      ⟨q + 1, by omega⟩ ⟨q + 1, by omega⟩ ⟨q, by omega⟩ (by simp; omega)

/-- Every distribution `π ∈ deltaSet p` has expected value `(p - 1) / 3`. -/
theorem pmfExpectFin_eq_of_mem_deltaSet {p : ℕ} (hp : 1 ≤ p) {π : PMF (Fin p)}
    (hπ : π ∈ deltaSet p) : pmfExpectFin π = ((p : ℝ) - 1) / 3 := by
  obtain ⟨μ, hm₁, hm₂, hm₃, hc⟩ := hπ
  have hsum := eq_pmfExpectFin_add_of_areCompatibleFin hm₁ hm₂ hm₃ hc
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  linarith

/-- A distribution `π : PMF (Fin p)` lies in `deltaSet p` iff `(π, π, π)` is compatible and
`pmfExpectFin π = (p - 1) / 3`. -/
theorem areCompatibleFin_self_iff_mem_deltaSet {p : ℕ} (hp : 1 ≤ p) {π : PMF (Fin p)} :
    (AreCompatibleFin π π π ∧ pmfExpectFin π = ((p : ℝ) - 1) / 3) ↔ π ∈ deltaSet p := by
  constructor
  · rintro ⟨⟨μ, c, hm₁, hm₂, hm₃, hc⟩, hexp⟩
    have hsum := eq_pmfExpectFin_add_of_areCompatibleFin hm₁ hm₂ hm₃ hc
    have hc_nat : c = p - 1 :=
      Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sub hp, Nat.cast_one]; linarith)
    exact ⟨μ, hm₁, hm₂, hm₃, fun t ht ↦ (hc t ht).trans hc_nat⟩
  · intro hπ; refine ⟨?_, pmfExpectFin_eq_of_mem_deltaSet hp hπ⟩
    obtain ⟨μ, hm₁, hm₂, hm₃, hc⟩ := hπ; exact ⟨μ, p - 1, hm₁, hm₂, hm₃, hc⟩

/-- The set `\Delta'_p` of distributions on `Fin p` having expected value `(p - 1) / 3`. -/
def deltaPrimeSet (p : ℕ) : Set (PMF (Fin p)) :=
  {π : PMF (Fin p) | pmfExpectFin π = ((p : ℝ) - 1) / 3}

/-- Definitional unfolding of `deltaPrimeSet`. -/
lemma deltaPrimeSet_def (p : ℕ) :
    deltaPrimeSet p = {π : PMF (Fin p) | pmfExpectFin π = ((p : ℝ) - 1) / 3} := rfl

/-- Membership characterization for `deltaPrimeSet p`. -/
@[simp, grind =] lemma mem_deltaPrimeSet_iff (p : ℕ) (π : PMF (Fin p)) :
    π ∈ deltaPrimeSet p ↔ pmfExpectFin π = ((p : ℝ) - 1) / 3 := Iff.rfl

/-- `deltaSet p` is contained in `deltaPrimeSet p`. -/
theorem deltaSet_subset_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) :
    deltaSet p ⊆ deltaPrimeSet p := fun _ hπ ↦ pmfExpectFin_eq_of_mem_deltaSet hp hπ

/-- For `p ≥ 1`, `deltaPrimeSet p` is nonempty. -/
theorem deltaPrimeSet_nonempty {p : ℕ} (hp : 1 ≤ p) : (deltaPrimeSet p).Nonempty :=
  (deltaSet_nonempty hp).mono (deltaSet_subset_deltaPrimeSet hp)

/-- Kleinberg–Sawin–Speyer maximum entropy `\lambda_p = \sup \{\eta(\pi) : \pi \in \Delta_p\}`. -/
noncomputable def lambdaVal (p : ℕ) : ℝ := sSup (pmfEntropy '' deltaSet p)

/-- Definitional unfolding of `lambdaVal`. -/
lemma lambdaVal_def (p : ℕ) : lambdaVal p = sSup (pmfEntropy '' deltaSet p) := rfl

/-- The relaxed maximum entropy `\lambda'_p = \sup \{\eta(\pi) : \pi \in \Delta'_p\}`. -/
noncomputable def lambdaPrimeVal (p : ℕ) : ℝ := sSup (pmfEntropy '' deltaPrimeSet p)

/-- Definitional unfolding of `lambdaPrimeVal`. -/
lemma lambdaPrimeVal_def (p : ℕ) :
    lambdaPrimeVal p = sSup (pmfEntropy '' deltaPrimeSet p) := rfl

/-- Any set of entropies of `PMF (Fin p)` is bounded above by `Real.log p`. -/
lemma bddAbove_pmfEntropy_image (p : ℕ) (S : Set (PMF (Fin p))) : BddAbove (pmfEntropy '' S) :=
  ⟨Real.log p, fun _ ⟨π, _, h⟩ ↦ h ▸ by simpa using pmfEntropy_le_log_card π⟩

/-- `pmfEntropy '' deltaSet p` is bounded above. -/
lemma bddAbove_pmfEntropy_deltaSet (p : ℕ) : BddAbove (pmfEntropy '' deltaSet p) :=
  bddAbove_pmfEntropy_image p (deltaSet p)

/-- `pmfEntropy '' deltaPrimeSet p` is bounded above. -/
lemma bddAbove_pmfEntropy_deltaPrimeSet (p : ℕ) : BddAbove (pmfEntropy '' deltaPrimeSet p) :=
  bddAbove_pmfEntropy_image p (deltaPrimeSet p)

/-- `\lambda_p \le \lambda'_p` for every `p ≥ 1`. -/
theorem lambdaVal_le_lambdaPrimeVal {p : ℕ} (hp : 1 ≤ p) : lambdaVal p ≤ lambdaPrimeVal p :=
  csSup_le_csSup (bddAbove_pmfEntropy_deltaPrimeSet p)
    ((deltaSet_nonempty hp).image pmfEntropy) (Set.image_mono (deltaSet_subset_deltaPrimeSet hp))

private lemma pmf_triple_map_toReal {p : ℕ} (μ : PMF (Fin p × Fin p × Fin p))
    (proj : Fin p × Fin p × Fin p → Fin p) (j : Fin p) :
    (μ.map proj j).toReal =
      ∑ t : Fin p × Fin p × Fin p, if j = proj t then (μ t).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun t _ ↦ by split_ifs <;> [exact μ.apply_ne_top t; simp]]
  exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp

private lemma sum_triple_proj₁ {p : ℕ} (v : (Fin p × Fin p × Fin p) → ℝ) (j : Fin p) :
    (∑ t : Fin p × Fin p × Fin p, if j = t.1 then v t else 0) =
      ∑ b : Fin p, ∑ c : Fin p, v (j, b, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j] <;> simp_all [Fintype.sum_prod_type, Ne.symm]

private lemma sum_triple_proj₂ {p : ℕ} (v : (Fin p × Fin p × Fin p) → ℝ) (j : Fin p) :
    (∑ t : Fin p × Fin p × Fin p, if j = t.2.1 then v t else 0) =
      ∑ a : Fin p, ∑ c : Fin p, v (a, j, c) := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j] <;> simp_all [Ne.symm]

private lemma sum_triple_proj₃ {p : ℕ} (v : (Fin p × Fin p × Fin p) → ℝ) (j : Fin p) :
    (∑ t : Fin p × Fin p × Fin p, if j = t.2.2 then v t else 0) =
      ∑ a : Fin p, ∑ b : Fin p, v (a, b, j) := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single j] <;> simp_all [Ne.symm]

/-- For `p ≥ 1`, `lambdaVal p` is attained as the maximum of `pmfEntropy` on `deltaSet p`. -/
theorem isGreatest_pmfEntropy_deltaSet {p : ℕ} (hp : 1 ≤ p) :
    IsGreatest (pmfEntropy '' deltaSet p) (lambdaVal p) := by
  let S3 : Set ((Fin p × Fin p × Fin p) → ℝ) :=
    {v | (∀ t, 0 ≤ v t) ∧ (∑ t, v t = 1) ∧
      (∀ t, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) ≠ p - 1 → v t = 0)}
  have hS3_closed : IsClosed S3 := by
    have h1 : IsClosed {v : (Fin p × Fin p × Fin p) → ℝ | ∀ t, 0 ≤ v t} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_apply t)
    have h2 : IsClosed {v : (Fin p × Fin p × Fin p) → ℝ | ∑ t, v t = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {v : (Fin p × Fin p × Fin p) → ℝ |
        ∀ t, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) ≠ p - 1 → v t = 0} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun t ↦ ?_
      by_cases ht : (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) ≠ p - 1
      · simpa [ht] using isClosed_eq (continuous_apply t) continuous_const
      · simp [ht]
    exact h1.inter (h2.inter h3)
  have hS3_compact : IsCompact S3 := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hS3_closed fun v ⟨hv0, hv1, _⟩ t _ ↦
      ⟨hv0 t, (Finset.single_le_sum (fun u _ ↦ hv0 u) (Finset.mem_univ t)).trans_eq hv1⟩
  let m₁ : ((Fin p × Fin p × Fin p) → ℝ) → (Fin p → ℝ) :=
    fun v j ↦ ∑ b : Fin p, ∑ c : Fin p, v (j, b, c)
  let m₂ : ((Fin p × Fin p × Fin p) → ℝ) → (Fin p → ℝ) :=
    fun v j ↦ ∑ a : Fin p, ∑ c : Fin p, v (a, j, c)
  let m₃ : ((Fin p × Fin p × Fin p) → ℝ) → (Fin p → ℝ) :=
    fun v j ↦ ∑ a : Fin p, ∑ b : Fin p, v (a, b, j)
  let Dreal : Set (Fin p → ℝ) := m₁ '' (S3 ∩ ({v | m₁ v = m₂ v} ∩ {v | m₂ v = m₃ v}))
  have hDreal_compact : IsCompact Dreal := (hS3_compact.inter_right
    ((isClosed_eq (continuous_pi fun _ ↦ by fun_prop) (continuous_pi fun _ ↦ by fun_prop)).inter
     (isClosed_eq (continuous_pi fun _ ↦ by fun_prop) (continuous_pi fun _ ↦ by fun_prop)))).image
    (continuous_pi fun _ ↦ by fun_prop)
  let toVec : PMF (Fin p) → (Fin p → ℝ) := fun π j ↦ (π j).toReal
  have himg : Dreal = toVec '' deltaSet p := by
    ext w; constructor
    · rintro ⟨v, ⟨⟨hv0, hv1, hvsupp⟩, hm12, hm23⟩, rfl⟩
      let μ : PMF (Fin p × Fin p × Fin p) := PMF.ofFintype (fun t ↦ ENNReal.ofReal (v t)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hv0 t, hv1, ENNReal.ofReal_one])
      have hμ_toReal : ∀ t, (μ t).toReal = v t := fun t ↦ ENNReal.toReal_ofReal (hv0 t)
      have hmap1 : ∀ j, (μ.map (fun t ↦ t.1) j).toReal = m₁ v j := fun j ↦ by
        rw [pmf_triple_map_toReal]; simp_rw [hμ_toReal]; exact sum_triple_proj₁ v j
      have hmap2 : ∀ j, (μ.map (fun t ↦ t.2.1) j).toReal = m₂ v j := fun j ↦ by
        rw [pmf_triple_map_toReal]; simp_rw [hμ_toReal]; exact sum_triple_proj₂ v j
      have hmap3 : ∀ j, (μ.map (fun t ↦ t.2.2) j).toReal = m₃ v j := fun j ↦ by
        rw [pmf_triple_map_toReal]; simp_rw [hμ_toReal]; exact sum_triple_proj₃ v j
      have heq12 : μ.map (fun t ↦ t.1) = μ.map (fun t ↦ t.2.1) := by ext j; rw [
        ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        hmap1 j, hmap2 j, hm12]
      have heq23 : μ.map (fun t ↦ t.2.1) = μ.map (fun t ↦ t.2.2) := by ext j; rw [
        ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        hmap2 j, hmap3 j, hm23]
      exact ⟨μ.map (fun t ↦ t.1), ⟨μ, rfl, heq12.symm, (heq12.trans heq23).symm, fun t ht ↦ by
        by_contra hne; exact (μ.mem_support_iff t).1 ht (by simp [μ, hvsupp t hne])⟩, funext hmap1⟩
    · rintro ⟨π, ⟨μ, hm₁, hm₂, hm₃, hsuppμ⟩, rfl⟩
      let v : (Fin p × Fin p × Fin p) → ℝ := fun t ↦ (μ t).toReal
      have hm1_eq : m₁ v = toVec π := funext fun j ↦ by
        dsimp [m₁, toVec]; rw [← sum_triple_proj₁ v j, ← pmf_triple_map_toReal μ _ j, hm₁]
      have hm2_eq : m₂ v = toVec π := funext fun j ↦ by
        dsimp [m₂, toVec]; rw [← sum_triple_proj₂ v j, ← pmf_triple_map_toReal μ _ j, hm₂]
      have hm3_eq : m₃ v = toVec π := funext fun j ↦ by
        dsimp [m₃, toVec]; rw [← sum_triple_proj₃ v j, ← pmf_triple_map_toReal μ _ j, hm₃]
      exact ⟨v, ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, μ.sum_toReal_eq_one, fun t ht ↦ by
        have h0 : μ t = 0 := by by_contra hne; exact ht (hsuppμ t ((μ.mem_support_iff t).2 hne))
        simp [v, h0]⟩, hm1_eq.trans hm2_eq.symm, hm2_eq.trans hm3_eq.symm⟩, hm1_eq⟩
  let H : (Fin p → ℝ) → ℝ := fun w ↦ ∑ j : Fin p, Real.negMulLog (w j)
  have hH_cont : Continuous H := by fun_prop
  obtain ⟨w₀, hw₀, hmax⟩ := hDreal_compact.exists_isMaxOn
    (by rw [himg]; exact (deltaSet_nonempty hp).image toVec) hH_cont.continuousOn
  have hgreat : IsGreatest (H '' Dreal) (H w₀) :=
    ⟨⟨w₀, hw₀, rfl⟩, fun _ ⟨w, hw, heq⟩ ↦ heq ▸ hmax hw⟩
  rw [← show pmfEntropy '' deltaSet p = H '' Dreal from by
    rw [himg, ← Set.image_comp]; exact Set.image_congr fun _ _ ↦ rfl] at hgreat
  rwa [← hgreat.csSup_eq] at hgreat

/-- There exists `π ∈ deltaSet p` attaining `pmfEntropy π = lambdaVal p`. -/
theorem exists_mem_deltaSet_pmfEntropy_eq_lambdaVal {p : ℕ} (hp : 1 ≤ p) :
    ∃ π ∈ deltaSet p, pmfEntropy π = lambdaVal p := by
  obtain ⟨⟨π, hπ, heq⟩, _⟩ := isGreatest_pmfEntropy_deltaSet hp; exact ⟨π, hπ, heq⟩

/-- `0 ≤ lambdaVal p` for all `p ≥ 1`. -/
theorem lambdaVal_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ lambdaVal p := by
  obtain ⟨π, _, hπ⟩ := exists_mem_deltaSet_pmfEntropy_eq_lambdaVal hp
  rw [← hπ]; exact pmfEntropy_nonneg π

/-- `lambdaVal p ≤ Real.log p` for all `p ≥ 1`. -/
theorem lambdaVal_le_log {p : ℕ} (hp : 1 ≤ p) : lambdaVal p ≤ Real.log p := by
  obtain ⟨π, _, hπ⟩ := exists_mem_deltaSet_pmfEntropy_eq_lambdaVal hp
  rw [← hπ]; simpa using pmfEntropy_le_log_card π

/-- Ellenberg–Gijswijt objective `\theta_p(\beta) = (\sum_{j=0}^{p-1} \beta^j)/\beta^{(p-1)/3}`. -/
noncomputable def thetaObj (p : ℕ) (β : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, β ^ j) / β ^ (((p : ℝ) - 1) / 3)

/-- Definitional unfolding of `thetaObj`. -/
lemma thetaObj_def (p : ℕ) (β : ℝ) :
    thetaObj p β = (∑ j ∈ Finset.range p, β ^ j) / β ^ (((p : ℝ) - 1) / 3) := rfl

private lemma sum_range_pow_pos {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ∑ k ∈ Finset.range p, ρ ^ k :=
  Finset.sum_pos' (fun _ _ ↦ pow_nonneg hρ.le _) ⟨0, Finset.mem_range.mpr hp, by simp⟩

/-- For `p ≥ 1` and `β > 0`, `thetaObj p β > 0`. -/
lemma thetaObj_pos {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) : 0 < thetaObj p β :=
  div_pos (sum_range_pow_pos hp hβ) (Real.rpow_pos_of_pos hβ _)

/-- At `β = 1`, `thetaObj p 1 = p`. -/
@[simp] lemma thetaObj_one (p : ℕ) : thetaObj p 1 = (p : ℝ) := by simp [thetaObj_def]

/-- For `p = 1`, `thetaObj 1 β = 1` for every `β : ℝ`. -/
@[simp] lemma thetaObj_one_left (β : ℝ) : thetaObj 1 β = 1 := by simp [thetaObj_def]

/-- The Ellenberg–Gijswijt base `\theta_p = \inf_{\beta > 0} \theta_p(\beta)`. -/
noncomputable def thetaVal (p : ℕ) : ℝ := sInf (thetaObj p '' Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `thetaVal`. -/
lemma thetaVal_def (p : ℕ) : thetaVal p = sInf (thetaObj p '' Set.Ioi (0 : ℝ)) := rfl

/-- Normalization sum for `psiDist` weights over `Fin p`. -/
lemma sum_psiDist_eq_one {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ j : Fin p, ENNReal.ofReal (ρ ^ (j : ℕ) / ∑ k ∈ Finset.range p, ρ ^ k) = 1 := by
  have hpos := sum_range_pow_pos hp hρ
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (pow_nonneg hρ.le _) hpos.le,
    ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k ↦ ρ ^ k) p, div_self hpos.ne',
    ENNReal.ofReal_one]

/-- The exponential-tilted geometric distribution `\psi_\rho` on `Fin p` with
`\psi_\rho(j) = \rho^j / \sum_{k=0}^{p-1} \rho^k`. -/
noncomputable def psiDist (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) : PMF (Fin p) :=
  PMF.ofFintype (fun j : Fin p ↦ ENNReal.ofReal (ρ ^ (j : ℕ) / ∑ k ∈ Finset.range p, ρ ^ k))
    (sum_psiDist_eq_one hp hρ)

/-- Definitional unfolding of `psiDist`. -/
lemma psiDist_def (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) :
    psiDist p hp ρ hρ = PMF.ofFintype
      (fun j : Fin p ↦ ENNReal.ofReal (ρ ^ (j : ℕ) / ∑ k ∈ Finset.range p, ρ ^ k))
      (sum_psiDist_eq_one hp hρ) := rfl

/-- Pointwise evaluation of `psiDist`. -/
lemma psiDist_apply (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) (j : Fin p) :
    psiDist p hp ρ hρ j = ENNReal.ofReal (ρ ^ (j : ℕ) / ∑ k ∈ Finset.range p, ρ ^ k) := rfl

/-- Real-valued probabilities of `psiDist`. -/
@[simp] lemma toReal_psiDist (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) (j : Fin p) :
    (psiDist p hp ρ hρ j).toReal = ρ ^ (j : ℕ) / ∑ k ∈ Finset.range p, ρ ^ k :=
  ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hρ.le _) (sum_range_pow_pos hp hρ).le)

/-- Every coordinate of `psiDist` has strictly positive probability. -/
lemma psiDist_pos (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) (j : Fin p) :
    0 < psiDist p hp ρ hρ j :=
  ENNReal.ofReal_pos.2 (div_pos (pow_pos hρ _) (sum_range_pow_pos hp hρ))

/-- The support of `psiDist` is all of `Fin p`. -/
@[simp] lemma support_psiDist (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) :
    (psiDist p hp ρ hρ).support = Set.univ := by ext j; simp [(psiDist_pos p hp ρ hρ j).ne']

/-- For `p ≥ 2`, `psiDist` is injective in `ρ > 0`. -/
theorem psiDist_injective {p : ℕ} (hp2 : 2 ≤ p) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (heq : psiDist p (by omega) ρ₁ hρ₁ = psiDist p (by omega) ρ₂ hρ₂) : ρ₁ = ρ₂ := by
  let j0 : Fin p := ⟨0, by omega⟩; let j1 : Fin p := ⟨1, by omega⟩
  have h0 := congrArg (fun π : PMF (Fin p) ↦ (π j0).toReal) heq
  have h1 := congrArg (fun π : PMF (Fin p) ↦ (π j1).toReal) heq
  simp only [toReal_psiDist, j0, j1, pow_zero, pow_one] at h0 h1
  have hz2 : 0 < ∑ k ∈ Finset.range p, ρ₂ ^ k := sum_range_pow_pos (by omega) hρ₂
  have hz_eq : ∑ k ∈ Finset.range p, ρ₁ ^ k = ∑ k ∈ Finset.range p, ρ₂ ^ k :=
    inv_injective (by simpa [one_div] using h0)
  rw [hz_eq] at h1; field_simp [hz2.ne'] at h1; exact h1

/-- When `0 < ρ ≤ 1`, `psiDist p hp ρ hρ` is decreasing. -/
theorem isDecreasingFinPMF_psiDist {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IsDecreasingFinPMF (psiDist p hp ρ hρ) := fun _ _ hij ↦ ENNReal.ofReal_le_ofReal
  (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ.le hρ1 hij) (sum_range_pow_pos hp hρ).le)

/-- When `0 < ρ < 1`, `psiDist p hp ρ hρ` is strictly decreasing. -/
theorem strictAnti_psiDist {p : ℕ} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAnti (psiDist p hp ρ hρ) := fun _ _ hij ↦ by
  rw [psiDist_apply, psiDist_apply, ENNReal.ofReal_lt_ofReal_iff]
  · exact div_lt_div_of_pos_right (pow_lt_pow_right_of_lt_one₀ hρ hρ1 hij) (sum_range_pow_pos hp hρ)
  · exact div_pos (pow_pos hρ _) (sum_range_pow_pos hp hρ)

/-- Explicit formula for the expectation of `psiDist`. -/
theorem pmfExpectFin_psiDist (p : ℕ) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) :
    pmfExpectFin (psiDist p hp ρ hρ) =
      (∑ j ∈ Finset.range p, (j : ℝ) * ρ ^ j) / (∑ k ∈ Finset.range p, ρ ^ k) := by
  rw [pmfExpectFin_def]; simp_rw [toReal_psiDist, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ρ ^ j * (j : ℝ)) p]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma pair_diff_mul_nonneg {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hlt : ρ₁ < ρ₂) (j k : ℕ) :
    0 ≤ ((k : ℝ) - (j : ℝ)) * (ρ₁ ^ j * ρ₂ ^ k - ρ₁ ^ k * ρ₂ ^ j) := by
  have hlt_case : ∀ {a b : ℕ}, a < b →
      0 ≤ ((b : ℝ) - (a : ℝ)) * (ρ₁ ^ a * ρ₂ ^ b - ρ₁ ^ b * ρ₂ ^ a) := fun {a b} hab ↦ by
    rw [show ρ₁ ^ a * ρ₂ ^ b - ρ₁ ^ b * ρ₂ ^ a =
        ρ₁ ^ a * ρ₂ ^ a * (ρ₂ ^ (b - a) - ρ₁ ^ (b - a)) by
      (conv_lhs => rw [← Nat.add_sub_cancel' hab.le, pow_add, pow_add]); ring]
    have h1 : 0 < (b : ℝ) - (a : ℝ) := sub_pos.2 (Nat.cast_lt.2 hab)
    have h2 : 0 < ρ₁ ^ a * ρ₂ ^ a := mul_pos (pow_pos hρ₁ a) (pow_pos (hρ₁.trans hlt) a)
    have h3 : 0 < ρ₂ ^ (b - a) - ρ₁ ^ (b - a) :=
      sub_pos.2 (pow_lt_pow_left₀ hlt hρ₁.le (Nat.sub_ne_zero_of_lt hab))
    positivity
  rcases Nat.lt_trichotomy j k with hjk | rfl | hkj
  · exact hlt_case hjk
  · simp
  · simpa [show ((k : ℝ) - (j : ℝ)) * (ρ₁ ^ j * ρ₂ ^ k - ρ₁ ^ k * ρ₂ ^ j) =
      ((j : ℝ) - (k : ℝ)) * (ρ₁ ^ k * ρ₂ ^ j - ρ₁ ^ j * ρ₂ ^ k) by ring] using hlt_case hkj

/-- For `p ≥ 2`, `ρ ↦ pmfExpectFin (psiDist p hp ρ hρ)` is strictly increasing on `(0, ∞)`. -/
theorem pmfExpectFin_psiDist_strictMono {p : ℕ} (hp2 : 2 ≤ p) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlt : ρ₁ < ρ₂) :
    pmfExpectFin (psiDist p (by omega) ρ₁ hρ₁) < pmfExpectFin (psiDist p (by omega) ρ₂ hρ₂) := by
  rw [pmfExpectFin_psiDist, pmfExpectFin_psiDist, div_lt_div_iff₀
    (sum_range_pow_pos (by omega) hρ₁) (sum_range_pow_pos (by omega) hρ₂), ← sub_pos]
  have hid : (∑ j ∈ Finset.range p, (j : ℝ) * ρ₂ ^ j) * (∑ k ∈ Finset.range p, ρ₁ ^ k) -
      (∑ j ∈ Finset.range p, (j : ℝ) * ρ₁ ^ j) * (∑ k ∈ Finset.range p, ρ₂ ^ k) =
      ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range p, ((k : ℝ) - (j : ℝ)) * ρ₁ ^ j * ρ₂ ^ k := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]; conv_lhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdouble : 2 * (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range p,
        ((k : ℝ) - (j : ℝ)) * ρ₁ ^ j * ρ₂ ^ k) =
      ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range p,
        ((k : ℝ) - (j : ℝ)) * (ρ₁ ^ j * ρ₂ ^ k - ρ₁ ^ k * ρ₂ ^ j) := by
    rw [two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpos2 : 0 < 2 * (∑ j ∈ Finset.range p, ∑ k ∈ Finset.range p,
      ((k : ℝ) - (j : ℝ)) * ρ₁ ^ j * ρ₂ ^ k) := by
    rw [hdouble, ← Finset.sum_product']
    exact Finset.sum_pos' (fun ⟨j, k⟩ _ ↦ pair_diff_mul_nonneg hρ₁ hlt j k) ⟨(0, 1),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
      by simpa using sub_pos.2 hlt⟩
  rw [hid]; linarith

private lemma sum_range_cast_nat {p : ℕ} (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  have h1 : ((2 * ∑ j ∈ Finset.range p, j : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using Finset.sum_range_id_mul_two p)
  push_cast [Nat.cast_sub hp] at h1; linarith

/-- For every `p ≥ 2`, there exists a unique `ρ > 0` such that `psiDist p hp ρ hρ` has expected
value `(p - 1) / 3`. -/
theorem existsUnique_rho_psiDist {p : ℕ} (hp2 : 2 ≤ p) :
    ∃! ρ : ℝ, ∃ hρ : 0 < ρ, pmfExpectFin (psiDist p (by omega) ρ hρ) = ((p : ℝ) - 1) / 3 := by
  let g : ℝ → ℝ := fun ρ ↦ ∑ j ∈ Finset.range p, ((j : ℝ) - ((p : ℝ) - 1) / 3) * ρ ^ j
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hg0 : g 0 < 0 := by
    rw [show g 0 = -(((p : ℝ) - 1) / 3) from by
      dsimp [g]; rw [Finset.sum_eq_single 0]; · simp
      · intro j _ hj0; simp [hj0]
      · intro hp0; exact absurd (Finset.mem_range.2 (by omega : 0 < p)) hp0]
    linarith
  have hg1 : 0 < g 1 := by
    rw [show g 1 = (p : ℝ) * ((p : ℝ) - 1) / 6 from by
      dsimp [g]; simp_rw [one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, sum_range_cast_nat (by omega : 1 ≤ p)]; ring]
    positivity
  obtain ⟨ρ, hρ_mem, hgρ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous g).continuousOn ⟨hg0, hg1⟩
  have hρ_pos : 0 < ρ := hρ_mem.1
  have hρ_exp : pmfExpectFin (psiDist p (by omega) ρ hρ_pos) = ((p : ℝ) - 1) / 3 := by
    rw [pmfExpectFin_psiDist, ← sub_eq_zero]
    have hz : ∑ k ∈ Finset.range p, ρ ^ k ≠ 0 := (sum_range_pow_pos (by omega) hρ_pos).ne'
    have hg_eq : g ρ = (∑ j ∈ Finset.range p, (j : ℝ) * ρ ^ j) -
        (((p : ℝ) - 1) / 3) * (∑ k ∈ Finset.range p, ρ ^ k) := by
      dsimp [g]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ j ∈ Finset.range p, (j : ℝ) * ρ ^ j) / (∑ k ∈ Finset.range p, ρ ^ k) -
      ((p : ℝ) - 1) / 3 = g ρ / (∑ k ∈ Finset.range p, ρ ^ k) from by rw [hg_eq]; field_simp,
      hgρ, zero_div]
  refine ⟨ρ, ⟨hρ_pos, hρ_exp⟩, fun r ⟨hr, hexpr⟩ ↦ ?_⟩
  rcases lt_trichotomy r ρ with hlt | rfl | hgt
  · linarith [pmfExpectFin_psiDist_strictMono hp2 hr hρ_pos hlt]
  · rfl
  · linarith [pmfExpectFin_psiDist_strictMono hp2 hρ_pos hr hgt]

/-- Unique positive parameter `\rho_p \in (0, 1)` where `\psi_\rho` has mean `(p - 1) / 3`. -/
noncomputable def rhoVal (p : ℕ) (hp2 : 2 ≤ p) : ℝ := (existsUnique_rho_psiDist hp2).exists.choose

/-- `rhoVal p hp2` is strictly positive. -/
theorem rhoVal_pos {p : ℕ} (hp2 : 2 ≤ p) : 0 < rhoVal p hp2 :=
  (existsUnique_rho_psiDist hp2).exists.choose_spec.1

/-- Expectation of `psiDist` at `rhoVal p hp2` is `(p - 1) / 3`. -/
theorem pmfExpectFin_psiDist_rhoVal {p : ℕ} (hp2 : 2 ≤ p) :
    pmfExpectFin (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) = ((p : ℝ) - 1) / 3 :=
  (existsUnique_rho_psiDist hp2).exists.choose_spec.2

/-- `psiDist` at `rhoVal p hp2` lies in `deltaPrimeSet p`. -/
theorem psiDist_rhoVal_mem_deltaPrimeSet {p : ℕ} (hp2 : 2 ≤ p) :
    psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) ∈ deltaPrimeSet p :=
  pmfExpectFin_psiDist_rhoVal hp2

/-- Characterization of `rhoVal p hp2` as the unique positive parameter giving expectation
`(p - 1) / 3`. -/
theorem eq_rhoVal_of_pmfExpectFin_psiDist {p : ℕ} (hp2 : 2 ≤ p) {ρ : ℝ} (hρ : 0 < ρ)
    (h : pmfExpectFin (psiDist p (by omega) ρ hρ) = ((p : ℝ) - 1) / 3) : ρ = rhoVal p hp2 :=
  (existsUnique_rho_psiDist hp2).unique ⟨hρ, h⟩ ⟨rhoVal_pos hp2, pmfExpectFin_psiDist_rhoVal hp2⟩

/-- `rhoVal p hp2 < 1` for every `p ≥ 2`. -/
theorem rhoVal_lt_one {p : ℕ} (hp2 : 2 ≤ p) : rhoVal p hp2 < 1 := by
  have hexp1 : pmfExpectFin (psiDist p (by omega) 1 zero_lt_one) = ((p : ℝ) - 1) / 2 := by
    rw [pmfExpectFin_psiDist]; simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_cast_nat (by omega : 1 ≤ p)]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    field_simp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h1 | hlt
  · have := pmfExpectFin_psiDist_rhoVal hp2
    rw [show psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) =
      psiDist p (by omega) 1 zero_lt_one from by congr 1; exact h1.symm] at this; linarith
  · linarith [pmfExpectFin_psiDist_strictMono hp2 zero_lt_one (rhoVal_pos hp2) hlt,
      pmfExpectFin_psiDist_rhoVal hp2]

/-- For `p ≥ 2`, `psiDist` at `rhoVal p hp2` is decreasing. -/
theorem isDecreasingFinPMF_psiDist_rhoVal {p : ℕ} (hp2 : 2 ≤ p) :
    IsDecreasingFinPMF (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) :=
  isDecreasingFinPMF_psiDist (by omega) (rhoVal_pos hp2) (rhoVal_lt_one hp2).le

/-- For `p ≥ 2`, `psiDist` at `rhoVal p hp2` is strictly decreasing. -/
theorem strictAnti_psiDist_rhoVal {p : ℕ} (hp2 : 2 ≤ p) :
    StrictAnti (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) :=
  strictAnti_psiDist (by omega) (rhoVal_pos hp2) (rhoVal_lt_one hp2)

/-- Optimal exponential-tilted parameter `\rho_p` (`rhoVal p` for `p ≥ 2`, `1` for `p = 1`). -/
noncomputable def optRhoVal (p : ℕ) : ℝ := if hp2 : 2 ≤ p then rhoVal p hp2 else 1

/-- Positivity of `optRhoVal p`. -/
lemma optRhoVal_pos (p : ℕ) : 0 < optRhoVal p := by
  dsimp [optRhoVal]; split_ifs with hp2; exacts [rhoVal_pos hp2, zero_lt_one]

/-- `optRhoVal p ≤ 1`. -/
lemma optRhoVal_le_one (p : ℕ) : optRhoVal p ≤ 1 := by
  dsimp [optRhoVal]; split_ifs with hp2; exacts [(rhoVal_lt_one hp2).le, le_rfl]

/-- Optimal exponential-tilted distribution on `Fin p` for all `p ≥ 1`. -/
noncomputable def optPsiDist (p : ℕ) (hp : 1 ≤ p) : PMF (Fin p) :=
  psiDist p hp (optRhoVal p) (optRhoVal_pos p)

/-- Definitional unfolding of `optPsiDist`. -/
lemma optPsiDist_def (p : ℕ) (hp : 1 ≤ p) :
    optPsiDist p hp = psiDist p hp (optRhoVal p) (optRhoVal_pos p) := rfl

/-- For `p ≥ 2`, `optPsiDist` coincides with `psiDist` at `rhoVal`. -/
lemma optPsiDist_eq_of_two_le {p : ℕ} (hp2 : 2 ≤ p) :
    optPsiDist p (by omega) = psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) := by
  simp only [optPsiDist, optRhoVal]; congr 1; simp [hp2]

/-- At `p = 1`, `optPsiDist 1 le_rfl = PMF.pure 0`. -/
lemma optPsiDist_one : optPsiDist 1 le_rfl = PMF.pure 0 := by
  ext j; fin_cases j; simp [optPsiDist, optRhoVal, psiDist_apply, PMF.pure_apply]

/-- For every `p ≥ 1`, `optPsiDist p hp ∈ deltaPrimeSet p`. -/
theorem optPsiDist_mem_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) : optPsiDist p hp ∈ deltaPrimeSet p := by
  by_cases hp2 : 2 ≤ p
  · rw [optPsiDist_eq_of_two_le hp2]; exact psiDist_rhoVal_mem_deltaPrimeSet hp2
  · have hp1 : p = 1 := by omega
    subst hp1; rw [mem_deltaPrimeSet_iff, optPsiDist_one, pmfExpectFin_pure]; norm_num

/-- For every `p ≥ 1`, `optPsiDist p hp` is decreasing. -/
theorem isDecreasingFinPMF_optPsiDist {p : ℕ} (hp : 1 ≤ p) : IsDecreasingFinPMF (optPsiDist p hp) :=
  isDecreasingFinPMF_psiDist hp (optRhoVal_pos p) (optRhoVal_le_one p)

private lemma crossEntropy_sum_psiDist {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β)
    (π : PMF (Fin p)) :
    ∑ j : Fin p, -(π j).toReal * Real.log (psiDist p hp β hβ j).toReal =
      Real.log (∑ k ∈ Finset.range p, β ^ k) - pmfExpectFin π * Real.log β := by
  have hz_pos : 0 < ∑ k ∈ Finset.range p, β ^ k := sum_range_pow_pos hp hβ
  have hterm : ∀ j : Fin p, -(π j).toReal * Real.log (psiDist p hp β hβ j).toReal =
      (π j).toReal * Real.log (∑ k ∈ Finset.range p, β ^ k) -
        ((π j).toReal * (j.1 : ℝ)) * Real.log β := fun j ↦ by
    rw [toReal_psiDist, Real.log_div (pow_pos hβ j.1).ne' hz_pos.ne', Real.log_pow]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, π.sum_toReal_eq_one, one_mul,
    ← pmfExpectFin_def]

/-- Exact cross-entropy formula for any `π : PMF (Fin p)` against `psiDist p hp β hβ`. -/
theorem pmfCrossEntropy_psiDist {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) (π : PMF (Fin p)) :
    InformationTheory.pmfCrossEntropy π (psiDist p hp β hβ) =
      ENNReal.ofReal (Real.log (∑ k ∈ Finset.range p, β ^ k) - pmfExpectFin π * Real.log β) := by
  rw [InformationTheory.pmfCrossEntropy_fintype (by simp), crossEntropy_sum_psiDist hp hβ π]

/-- Cross-entropy formula for `π ∈ deltaPrimeSet p` against `psiDist p hp β hβ`:
`H_×(π, ψ_β) = log θ_p(β)`. -/
theorem pmfCrossEntropy_psiDist_of_mem_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β)
    {π : PMF (Fin p)} (hπ : π ∈ deltaPrimeSet p) :
    InformationTheory.pmfCrossEntropy π (psiDist p hp β hβ) =
      ENNReal.ofReal (Real.log (thetaObj p β)) := by
  rw [pmfCrossEntropy_psiDist hp hβ π, (mem_deltaPrimeSet_iff p π).1 hπ]; congr 1
  rw [thetaObj_def, Real.log_div (sum_range_pow_pos hp hβ).ne' (Real.rpow_pos_of_pos hβ _).ne',
    Real.log_rpow hβ]

/-- For `p ≥ 1` and `β > 0`, `0 ≤ Real.log (thetaObj p β)`. -/
lemma zero_le_log_thetaObj {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    0 ≤ Real.log (thetaObj p β) := by
  obtain ⟨π, hπ⟩ := deltaPrimeSet_nonempty hp
  rw [← show ∑ j : Fin p, -(π j).toReal * Real.log (psiDist p hp β hβ j).toReal =
      Real.log (thetaObj p β) by
    rw [crossEntropy_sum_psiDist hp hβ π, (mem_deltaPrimeSet_iff p π).1 hπ, thetaObj_def,
      Real.log_div (sum_range_pow_pos hp hβ).ne' (Real.rpow_pos_of_pos hβ _).ne', Real.log_rpow hβ]]
  exact Finset.sum_nonneg fun j _ ↦ by
    have hposj := ENNReal.toReal_pos (psiDist_pos p hp β hβ j).ne' (PMF.apply_ne_top _ _)
    have hle1 := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (psiDist p hp β hβ) j)
    nlinarith [ENNReal.toReal_nonneg (a := π j), Real.log_nonpos hposj.le hle1]

/-- For every `π ∈ deltaPrimeSet p` and `β > 0`, `pmfEntropy π ≤ Real.log (thetaObj p β)`. -/
theorem pmfEntropy_le_log_thetaObj_of_mem_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β)
    {π : PMF (Fin p)} (hπ : π ∈ deltaPrimeSet p) : pmfEntropy π ≤ Real.log (thetaObj p β) := by
  have hgibbs := InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy π (psiDist p hp β hβ)
  rwa [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, ← pmfEntropy_def,
    pmfCrossEntropy_psiDist_of_mem_deltaPrimeSet hp hβ hπ,
    ENNReal.ofReal_le_ofReal_iff (zero_le_log_thetaObj hp hβ)] at hgibbs

/-- For `π ∈ deltaPrimeSet p` and `β > 0`, `pmfEntropy π = Real.log (thetaObj p β)` iff
`π = psiDist p hp β hβ`. -/
theorem pmfEntropy_eq_log_thetaObj_iff_of_mem_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) {β : ℝ}
    (hβ : 0 < β) {π : PMF (Fin p)} (hπ : π ∈ deltaPrimeSet p) :
    pmfEntropy π = Real.log (thetaObj p β) ↔ π = psiDist p hp β hβ := by
  have hp_fin : InformationTheory.pmfShannonEntropy π ≠ ∞ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  rw [← InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin,
    pmfCrossEntropy_psiDist_of_mem_deltaPrimeSet hp hβ hπ,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, ← pmfEntropy_def,
    ENNReal.ofReal_eq_ofReal_iff (zero_le_log_thetaObj hp hβ) (pmfEntropy_nonneg π), eq_comm]

private lemma pmfEntropy_optPsiDist_eq_log_thetaObj {p : ℕ} (hp : 1 ≤ p) :
    pmfEntropy (optPsiDist p hp) = Real.log (thetaObj p (optRhoVal p)) :=
  (pmfEntropy_eq_log_thetaObj_iff_of_mem_deltaPrimeSet hp (optRhoVal_pos p)
    (optPsiDist_mem_deltaPrimeSet hp)).2 rfl

private lemma isLeast_thetaObj_optRhoVal {p : ℕ} (hp : 1 ≤ p) :
    IsLeast (thetaObj p '' Set.Ioi (0 : ℝ)) (thetaObj p (optRhoVal p)) := by
  refine ⟨⟨optRhoVal p, optRhoVal_pos p, rfl⟩, fun _ ⟨β, hβ, heq⟩ ↦ ?_⟩; rw [← heq]
  have hlog : Real.log (thetaObj p (optRhoVal p)) ≤ Real.log (thetaObj p β) := by
    rw [← pmfEntropy_optPsiDist_eq_log_thetaObj hp]
    exact pmfEntropy_le_log_thetaObj_of_mem_deltaPrimeSet hp hβ (optPsiDist_mem_deltaPrimeSet hp)
  exact (Real.log_le_log_iff (thetaObj_pos hp (optRhoVal_pos p)) (thetaObj_pos hp hβ)).1 hlog

private lemma thetaVal_eq_thetaObj_optRhoVal {p : ℕ} (hp : 1 ≤ p) :
    thetaVal p = thetaObj p (optRhoVal p) := by
  rw [thetaVal_def, (isLeast_thetaObj_optRhoVal hp).csInf_eq]

/-- `thetaObj p` attains its global infimum `thetaVal p` on `(0, ∞)` at `optRhoVal p`. -/
theorem isLeast_thetaObj {p : ℕ} (hp : 1 ≤ p) :
    IsLeast (thetaObj p '' Set.Ioi (0 : ℝ)) (thetaVal p) := by
  rw [thetaVal_eq_thetaObj_optRhoVal hp]; exact isLeast_thetaObj_optRhoVal hp

/-- For `p ≥ 2`, `thetaVal p = thetaObj p (rhoVal p hp2)`. -/
theorem thetaVal_eq_thetaObj_rhoVal {p : ℕ} (hp2 : 2 ≤ p) :
    thetaVal p = thetaObj p (rhoVal p hp2) := by
  rw [thetaVal_eq_thetaObj_optRhoVal (by omega)]; simp [optRhoVal, hp2]

/-- At `p = 1`, `thetaVal 1 = 1`. -/
@[simp] theorem thetaVal_one : thetaVal 1 = 1 := by
  rw [thetaVal_eq_thetaObj_optRhoVal le_rfl]; simp [optRhoVal]

/-- For every `p ≥ 1`, `0 < thetaVal p`. -/
theorem thetaVal_pos {p : ℕ} (hp : 1 ≤ p) : 0 < thetaVal p := by
  rw [thetaVal_eq_thetaObj_optRhoVal hp]; exact thetaObj_pos hp (optRhoVal_pos p)

/-- For every `p ≥ 1`, `1 ≤ thetaVal p`. -/
theorem one_le_thetaVal {p : ℕ} (hp : 1 ≤ p) : 1 ≤ thetaVal p := by
  rw [thetaVal_eq_thetaObj_optRhoVal hp]
  exact (Real.log_nonneg_iff (thetaObj_pos hp (optRhoVal_pos p))).1
    (zero_le_log_thetaObj hp (optRhoVal_pos p))

/-- For every `p ≥ 1`, `thetaVal p ≤ p`. -/
theorem thetaVal_le_self {p : ℕ} (hp : 1 ≤ p) : thetaVal p ≤ (p : ℝ) :=
  (isLeast_thetaObj hp).2 ⟨1, zero_lt_one, thetaObj_one p⟩

/-- Entropy of `optPsiDist p hp` equals `Real.log (thetaVal p)`. -/
theorem pmfEntropy_optPsiDist {p : ℕ} (hp : 1 ≤ p) :
    pmfEntropy (optPsiDist p hp) = Real.log (thetaVal p) := by
  rw [pmfEntropy_optPsiDist_eq_log_thetaObj hp, thetaVal_eq_thetaObj_optRhoVal hp]

/-- For `p ≥ 2`, entropy of `psiDist` at `rhoVal p hp2` equals `Real.log (thetaVal p)`. -/
theorem pmfEntropy_psiDist_rhoVal {p : ℕ} (hp2 : 2 ≤ p) :
    pmfEntropy (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) = Real.log (thetaVal p) := by
  rw [← optPsiDist_eq_of_two_le hp2, pmfEntropy_optPsiDist (by omega)]

/-- For every `p ≥ 2`, `1 < thetaVal p`. -/
theorem one_lt_thetaVal {p : ℕ} (hp2 : 2 ≤ p) : 1 < thetaVal p := by
  have hne0 : pmfEntropy (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) ≠ 0 := by
    intro h0; obtain ⟨a, ha⟩ := (pmfEntropy_eq_zero_iff _).1 h0
    let j : Fin p := if a = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj_ne : j ≠ a := by
      dsimp [j]; split_ifs with ha0; · rw [ha0]; simp [Fin.ext_iff]
      · exact Ne.symm ha0
    have hpos := psiDist_pos p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) j
    rw [ha, PMF.pure_apply] at hpos; simp [hj_ne] at hpos
  exact (Real.log_pos_iff (thetaVal_pos (by omega)).le).1
    (by rw [← pmfEntropy_psiDist_rhoVal hp2]; exact lt_of_le_of_ne (pmfEntropy_nonneg _) hne0.symm)

/-- For every `p ≥ 2`, `thetaVal p < p`. -/
theorem thetaVal_lt_self {p : ℕ} (hp2 : 2 ≤ p) : thetaVal p < (p : ℝ) := by
  refine lt_of_le_of_ne (thetaVal_le_self (by omega)) fun heq ↦ ?_
  have hlog : pmfEntropy (psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2)) =
      Real.log (thetaObj p 1) := by rw [pmfEntropy_psiDist_rhoVal hp2, heq, thetaObj_one]
  have hpsi := (pmfEntropy_eq_log_thetaObj_iff_of_mem_deltaPrimeSet (by omega) zero_lt_one
    (psiDist_rhoVal_mem_deltaPrimeSet hp2)).1 hlog
  exact (rhoVal_lt_one hp2).ne (psiDist_injective hp2 (rhoVal_pos hp2) zero_lt_one hpsi)

/-- Every `π ∈ deltaPrimeSet p` satisfies `pmfEntropy π ≤ Real.log (thetaVal p)`. -/
theorem pmfEntropy_le_log_thetaVal_of_mem_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p)
    {π : PMF (Fin p)} (hπ : π ∈ deltaPrimeSet p) : pmfEntropy π ≤ Real.log (thetaVal p) := by
  rw [thetaVal_eq_thetaObj_optRhoVal hp]
  exact pmfEntropy_le_log_thetaObj_of_mem_deltaPrimeSet hp (optRhoVal_pos p) hπ

/-- For `p ≥ 2` and `π ∈ deltaPrimeSet p`, `pmfEntropy π = Real.log (thetaVal p)` iff
`π = psiDist p hp (rhoVal p hp2) (rhoVal_pos hp2)`. -/
theorem pmfEntropy_eq_log_thetaVal_iff_of_mem_deltaPrimeSet {p : ℕ} (hp2 : 2 ≤ p)
    {π : PMF (Fin p)} (hπ : π ∈ deltaPrimeSet p) :
    pmfEntropy π = Real.log (thetaVal p) ↔
      π = psiDist p (by omega) (rhoVal p hp2) (rhoVal_pos hp2) := by
  rw [thetaVal_eq_thetaObj_rhoVal hp2]
  exact pmfEntropy_eq_log_thetaObj_iff_of_mem_deltaPrimeSet (by omega) (rhoVal_pos hp2) hπ

/-- For `p ≥ 1`, `Real.log (thetaVal p)` is the greatest value of `pmfEntropy` on
`deltaPrimeSet p`. -/
theorem isGreatest_pmfEntropy_deltaPrimeSet {p : ℕ} (hp : 1 ≤ p) :
    IsGreatest (pmfEntropy '' deltaPrimeSet p) (Real.log (thetaVal p)) :=
  ⟨⟨optPsiDist p hp, optPsiDist_mem_deltaPrimeSet hp, pmfEntropy_optPsiDist hp⟩,
    fun _ ⟨_, hπ, heq⟩ ↦ heq ▸ pmfEntropy_le_log_thetaVal_of_mem_deltaPrimeSet hp hπ⟩

/-- `\lambda'_p = \log \theta_p` for every `p ≥ 1`. -/
theorem lambdaPrimeVal_eq_log_thetaVal {p : ℕ} (hp : 1 ≤ p) :
    lambdaPrimeVal p = Real.log (thetaVal p) := (isGreatest_pmfEntropy_deltaPrimeSet hp).csSup_eq

/-- `e^{\lambda'_p} = \theta_p` for every `p ≥ 1`. -/
theorem exp_lambdaPrimeVal_eq_thetaVal {p : ℕ} (hp : 1 ≤ p) :
    Real.exp (lambdaPrimeVal p) = thetaVal p := by
  rw [lambdaPrimeVal_eq_log_thetaVal hp, Real.exp_log (thetaVal_pos hp)]

/-- For `π ∈ deltaPrimeSet p`, `pmfEntropy π = lambdaPrimeVal p` iff `π = optPsiDist p hp`. -/
theorem pmfEntropy_eq_lambdaPrimeVal_iff {p : ℕ} (hp : 1 ≤ p) {π : PMF (Fin p)}
    (hπ : π ∈ deltaPrimeSet p) : pmfEntropy π = lambdaPrimeVal p ↔ π = optPsiDist p hp := by
  rw [lambdaPrimeVal_eq_log_thetaVal hp, thetaVal_eq_thetaObj_optRhoVal hp]
  exact pmfEntropy_eq_log_thetaObj_iff_of_mem_deltaPrimeSet hp (optRhoVal_pos p) hπ

/-- `0 ≤ lambdaPrimeVal p` for every `p ≥ 1`. -/
theorem lambdaPrimeVal_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ lambdaPrimeVal p := by
  rw [lambdaPrimeVal_eq_log_thetaVal hp, ← pmfEntropy_optPsiDist hp]; exact pmfEntropy_nonneg _

/-- `lambdaPrimeVal p ≤ Real.log p` for every `p ≥ 1`. -/
theorem lambdaPrimeVal_le_log {p : ℕ} (hp : 1 ≤ p) : lambdaPrimeVal p ≤ Real.log p := by
  rw [lambdaPrimeVal_eq_log_thetaVal hp]
  exact Real.log_le_log (thetaVal_pos hp) (thetaVal_le_self hp)

/-- `\lambda_p \le \log \theta_p` for every `p ≥ 1`. -/
theorem lambdaVal_le_log_thetaVal {p : ℕ} (hp : 1 ≤ p) : lambdaVal p ≤ Real.log (thetaVal p) :=
  (lambdaVal_le_lambdaPrimeVal hp).trans_eq (lambdaPrimeVal_eq_log_thetaVal hp)

end EntropyAndOptimizer

end Papers.arxiv_1608_05740
