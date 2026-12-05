module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, "Emergence of the giant
   weak-component in directed random graphs with arbitrary degree distributions",
   arXiv:1607.03793, https://arxiv.org/abs/1607.03793v1, DOI:
   https://doi.org/10.1103/PhysRevE.94.012315. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Definitions for Directed Random Graphs and Weak-Component Generating Functions

Canonical definitions and foundational API under standard Lean axioms for
arbitrary bivariate degree distributions and weak-component generating functions
in Ivan Kryven, *Emergence of the giant weak-component in directed random graphs
with arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical Review E
94, 012315, 2016).

## Main declarations

- `Papers.arxiv_1607_03793.probMass`, `HasMoment`, `moment`, `HasSecondMoments`,
  `IsEdgeBalanced`, `meanDegree`: bivariate degree distributions on `PMF (ℕ × ℕ)`,
  summability-guarded partial moments, and in-degree and out-degree balance.
- `Papers.arxiv_1607_03793.digraphDegreePMF`, `undirectedDegreePMF`: empirical
  bivariate degree distribution of a finite `Digraph` and induced total-degree
  distribution on `PMF ℕ`.
- `Papers.arxiv_1607_03793.bivariatePGFComplex`, `bivariatePGF`, `inBiasedPGF`,
  `outBiasedPGF`, `excessInDegreePMF`, `excessOutDegreePMF`: bivariate degree
  generating functions and excess-degree probability mass functions.
- `Papers.arxiv_1607_03793.weakOutPGF`, `weakInPGF`, `weakPGF`,
  `giantWeakFraction`, `weakCriterionParam`, `branchingSpectralRadius`,
  `inOutCriterionParam`, `molloyReedParam`: two-type weak-component size
  generating functions, survival fraction, and moment threshold parameters.

## Source correspondence

- `GWC.tex` lines 78-110 (`eq:MoM`, `eq:requirement`, `eq:transform`, `eq:Ux`, `eq:Uy`):
  bivariate degree distributions, moments, generating functions, and edge-end sampling.
- `GWC.tex` lines 124-245 (`eq:Win`, `eq:Wout`, `eq:W`, `eq:new`, `eq:criterion`,
  `eq:criterionMolloy`, `eq:criterionNewman`): weak-component generating functions
  and giant-component criteria.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies
verified in `WeakComponent`.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal

/-! ### Bivariate Degree Distributions and Moments -/

/-- Real point mass `u(n, k)` of a bivariate degree distribution `u : PMF (ℕ × ℕ)`
at in-degree `n` and out-degree `k`. -/
noncomputable def probMass (u : PMF (ℕ × ℕ)) (n k : ℕ) : ℝ :=
  (u (n, k)).toReal

theorem probMass_def (u : PMF (ℕ × ℕ)) :
    probMass u = fun (n k : ℕ) ↦ (u (n, k)).toReal := by rfl

theorem probMass_apply (u : PMF (ℕ × ℕ)) (n k : ℕ) :
    probMass u n k = (u (n, k)).toReal := by rfl

/-- Nonnegativity of point masses `u(n, k)`. -/
theorem probMass_nonneg (u : PMF (ℕ × ℕ)) (n k : ℕ) : 0 ≤ probMass u n k :=
  ENNReal.toReal_nonneg

/-- Upper bound `u(n, k) ≤ 1` for every degree pair `(n, k)`. -/
theorem probMass_le_one (u : PMF (ℕ × ℕ)) (n k : ℕ) : probMass u n k ≤ 1 := by
  simpa [probMass] using ENNReal.toReal_mono ENNReal.one_ne_top (u.coe_le_one (n, k))

private theorem summable_toReal_pmf {α : Type*} (p : PMF α) :
    Summable (fun a : α ↦ (p a).toReal) := by
  have hne : (∑' a : α, p a) ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hne

private theorem tsum_toReal_pmf {α : Type*} (p : PMF α) :
    (∑' a : α, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a ↦ p.apply_ne_top a), p.tsum_coe, ENNReal.toReal_one]

/-- Summability of `probMass u p.1 p.2` over `p : ℕ × ℕ`. -/
theorem summable_probMass (u : PMF (ℕ × ℕ)) :
    Summable (fun p : ℕ × ℕ ↦ probMass u p.1 p.2) :=
  summable_toReal_pmf u

/-- Total probability normalization `∑'_p u(p.1, p.2) = 1`. -/
theorem tsum_probMass (u : PMF (ℕ × ℕ)) :
    (∑' p : ℕ × ℕ, probMass u p.1 p.2) = 1 :=
  tsum_toReal_pmf u

/-- Summability guard for the `(i, j)`-th partial moment `∑_{n,k} n^i k^j u(n,k)`. -/
def HasMoment (u : PMF (ℕ × ℕ)) (i j : ℕ) : Prop :=
  Summable fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal

theorem hasMoment_def (u : PMF (ℕ × ℕ)) (i j : ℕ) :
    HasMoment u i j =
      Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal) := by rfl

@[simp]
theorem hasMoment_iff {u : PMF (ℕ × ℕ)} {i j : ℕ} :
    HasMoment u i j ↔
      Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal) := by rfl

/-- Partial moment `μ_{i,j} = ∑'_{n,k} n^i k^j u(n,k)` of a bivariate distribution. -/
noncomputable def moment (u : PMF (ℕ × ℕ)) (i j : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal

theorem moment_def (u : PMF (ℕ × ℕ)) :
    moment u = fun (i j : ℕ) ↦
      ∑' p : ℕ × ℕ, (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal := by rfl

theorem moment_apply (u : PMF (ℕ × ℕ)) (i j : ℕ) :
    moment u i j = ∑' p : ℕ × ℕ, (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j * (u p).toReal := by rfl

/-- Nonnegativity of every partial moment `μ_{i,j}`. -/
theorem moment_nonneg (u : PMF (ℕ × ℕ)) (i j : ℕ) : 0 ≤ moment u i j :=
  tsum_nonneg fun _ ↦ by positivity

/-- Every bivariate `PMF` has a summable `(0, 0)`-moment. -/
theorem hasMoment_zero_zero (u : PMF (ℕ × ℕ)) : HasMoment u 0 0 := by
  simpa [HasMoment] using summable_toReal_pmf u

/-- Normalization `μ_{0,0} = 1` for every bivariate `PMF`. -/
@[simp]
theorem moment_zero_zero (u : PMF (ℕ × ℕ)) : moment u 0 0 = 1 := by
  simpa [moment] using tsum_toReal_pmf u

private lemma natCast_pow_le_one_add_pow (m a b : ℕ) (hab : a ≤ b) :
    (m : ℝ) ^ a ≤ 1 + (m : ℝ) ^ b := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne a 0 with rfl | ha
    · simp only [Nat.cast_zero, pow_zero]
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ b := by positivity
      linarith
    · rw [Nat.cast_zero, zero_pow ha]
      positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hpow : (m : ℝ) ^ a ≤ (m : ℝ) ^ b := pow_le_pow_right₀ hm1 hab
    linarith

/-- Lower pure in-degree moments are summable whenever a higher pure in-degree moment is. -/
theorem HasMoment.mono_left {u : PMF (ℕ × ℕ)} {i₁ i₂ : ℕ}
    (h : HasMoment u i₂ 0) (hi : i₁ ≤ i₂) : HasMoment u i₁ 0 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((hasMoment_zero_zero u).add h)
  have hp := natCast_pow_le_one_add_pow p.1 i₁ i₂ hi
  have hmass : 0 ≤ (u p).toReal := ENNReal.toReal_nonneg
  nlinarith [pow_zero (p.2 : ℝ), mul_le_mul_of_nonneg_right hp hmass]

/-- Lower pure out-degree moments are summable whenever a higher pure out-degree moment is. -/
theorem HasMoment.mono_right {u : PMF (ℕ × ℕ)} {j₁ j₂ : ℕ}
    (h : HasMoment u 0 j₂) (hj : j₁ ≤ j₂) : HasMoment u 0 j₁ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((hasMoment_zero_zero u).add h)
  have hp := natCast_pow_le_one_add_pow p.2 j₁ j₂ hj
  have hmass : 0 ≤ (u p).toReal := ENNReal.toReal_nonneg
  nlinarith [pow_zero (p.1 : ℝ), mul_le_mul_of_nonneg_right hp hmass]

/-- Predicate asserting finiteness of both second pure moments `μ_{2,0}` and `μ_{0,2}`. -/
def HasSecondMoments (u : PMF (ℕ × ℕ)) : Prop :=
  HasMoment u 2 0 ∧ HasMoment u 0 2

theorem hasSecondMoments_def (u : PMF (ℕ × ℕ)) :
    HasSecondMoments u = (HasMoment u 2 0 ∧ HasMoment u 0 2) := by rfl

@[simp]
theorem hasSecondMoments_iff {u : PMF (ℕ × ℕ)} :
    HasSecondMoments u ↔ HasMoment u 2 0 ∧ HasMoment u 0 2 := by rfl

theorem HasSecondMoments.two_zero {u : PMF (ℕ × ℕ)} (h : HasSecondMoments u) :
    HasMoment u 2 0 := h.1

theorem HasSecondMoments.zero_two {u : PMF (ℕ × ℕ)} (h : HasSecondMoments u) :
    HasMoment u 0 2 := h.2

theorem HasSecondMoments.one_zero {u : PMF (ℕ × ℕ)} (h : HasSecondMoments u) :
    HasMoment u 1 0 := h.1.mono_left (by decide)

theorem HasSecondMoments.zero_one {u : PMF (ℕ × ℕ)} (h : HasSecondMoments u) :
    HasMoment u 0 1 := h.2.mono_right (by decide)

/-- Finite second pure moments imply summability of the mixed moment `μ_{1,1}`. -/
theorem HasSecondMoments.one_one {u : PMF (ℕ × ℕ)} (h : HasSecondMoments u) :
    HasMoment u 1 1 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (h.1.add h.2)
  have hsq : 0 ≤ ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 := sq_nonneg _
  have hle : (p.1 : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) ^ 2 * 1 + 1 * (p.2 : ℝ) ^ 2 := by
    nlinarith
  have hmass : 0 ≤ (u p).toReal := ENNReal.toReal_nonneg
  simpa [pow_one, add_mul] using mul_le_mul_of_nonneg_right hle hmass

/-- Finite-support distributions have moments of every order. -/
theorem hasMoment_of_finite_support {u : PMF (ℕ × ℕ)} (hfin : u.support.Finite)
    (i j : ℕ) : HasMoment u i j := by
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ ?_
  have hp' : p ∉ u.support := by simpa using hp
  have hu0 : u p = 0 := by simpa [PMF.mem_support_iff] using hp'
  simp [hu0]

/-- Finite-support distributions have finite second moments. -/
theorem hasSecondMoments_of_finite_support {u : PMF (ℕ × ℕ)} (hfin : u.support.Finite) :
    HasSecondMoments u :=
  ⟨hasMoment_of_finite_support hfin 2 0, hasMoment_of_finite_support hfin 0 2⟩

/-- For integer-valued degrees, `μ_{1,0} ≤ μ_{2,0}` under finite second in-moment. -/
theorem moment_one_zero_le_two_zero {u : PMF (ℕ × ℕ)} (h : HasMoment u 2 0) :
    moment u 1 0 ≤ moment u 2 0 := by
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (h.mono_left (by decide)) h
  have hp : (p.1 : ℝ) ^ 1 ≤ (p.1 : ℝ) ^ 2 := by
    rcases eq_or_ne p.1 0 with h0 | h0
    · simp [h0]
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0) (by decide)
  simpa using mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg

/-- For integer-valued degrees, `μ_{0,1} ≤ μ_{0,2}` under finite second out-moment. -/
theorem moment_zero_one_le_zero_two {u : PMF (ℕ × ℕ)} (h : HasMoment u 0 2) :
    moment u 0 1 ≤ moment u 0 2 := by
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (h.mono_right (by decide)) h
  have hp : (p.2 : ℝ) ^ 1 ≤ (p.2 : ℝ) ^ 2 := by
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [h0]
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0) (by decide)
  simpa using mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg

/-- Edge-balance condition `μ_{1,0} = μ_{0,1}` with summable first moments. -/
def IsEdgeBalanced (u : PMF (ℕ × ℕ)) : Prop :=
  HasMoment u 1 0 ∧ HasMoment u 0 1 ∧ moment u 1 0 = moment u 0 1

theorem isEdgeBalanced_def (u : PMF (ℕ × ℕ)) :
    IsEdgeBalanced u = (HasMoment u 1 0 ∧ HasMoment u 0 1 ∧ moment u 1 0 = moment u 0 1) := by
  rfl

@[simp]
theorem isEdgeBalanced_iff {u : PMF (ℕ × ℕ)} :
    IsEdgeBalanced u ↔ HasMoment u 1 0 ∧ HasMoment u 0 1 ∧ moment u 1 0 = moment u 0 1 := by
  rfl

/-- Mean in-degree `μ = μ_{1,0}` (equal to `μ_{0,1}` when `IsEdgeBalanced u`). -/
noncomputable def meanDegree (u : PMF (ℕ × ℕ)) : ℝ :=
  moment u 1 0

theorem meanDegree_def (u : PMF (ℕ × ℕ)) : meanDegree u = moment u 1 0 := by rfl

theorem IsEdgeBalanced.moment_zero_one_eq {u : PMF (ℕ × ℕ)} (h : IsEdgeBalanced u) :
    moment u 0 1 = meanDegree u :=
  h.2.2.symm

/-! ### Empirical Digraph Degree Distribution and Induced Undirected Distribution -/

private lemma sum_uniform_card_inv (V : Type*) [Fintype V] [Nonempty V] :
    (∑ _ : V, (Fintype.card V : ℝ≥0∞)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · exact ENNReal.natCast_ne_top (Fintype.card V)

/-- Empirical bivariate degree distribution `(d^-(v), d^+(v))` of a uniformly
sampled vertex in a finite nonempty `Digraph`. -/
noncomputable def digraphDegreePMF {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) : PMF (ℕ × ℕ) :=
  (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (sum_uniform_card_inv V)).map fun v ↦ (D.inDegree v, D.outDegree v)

/-- Point mass of `digraphDegreePMF D` at `(n, k)` equals the fraction of vertices
having in-degree `n` and out-degree `k`. -/
theorem probMass_digraphDegreePMF {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (n k : ℕ) :
    probMass (digraphDegreePMF D) n k =
      (∑ v : V, if D.inDegree v = n ∧ D.outDegree v = k then (1 : ℝ) else 0) /
        (Fintype.card V : ℝ) := by
  classical
  simp only [probMass, digraphDegreePMF, PMF.map_apply, tsum_fintype, PMF.ofFintype_apply]
  rw [ENNReal.toReal_sum (fun v _ ↦ by
    split_ifs
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · simp), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : ((n, k) = (D.inDegree v, D.outDegree v)) ↔
      (D.inDegree v = n ∧ D.outDegree v = k) := by
    simp [Prod.ext_iff, eq_comm]
  split_ifs with h1 h2 h2
  · simp [ENNReal.toReal_inv, div_eq_inv_mul]
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · simp

/-- One-dimensional total-degree distribution `d(l) = ∑_{n+k=l} u(n,k)` obtained
by disregarding edge orientations. -/
noncomputable def undirectedDegreePMF (u : PMF (ℕ × ℕ)) : PMF ℕ :=
  u.map fun p ↦ p.1 + p.2

theorem undirectedDegreePMF_def (u : PMF (ℕ × ℕ)) :
    undirectedDegreePMF u = u.map fun p ↦ p.1 + p.2 := by rfl

/-- Summability guard for the `i`-th moment of a univariate degree distribution. -/
def UnivariateHasMoment (d : PMF ℕ) (i : ℕ) : Prop :=
  Summable fun l : ℕ ↦ (l : ℝ) ^ i * (d l).toReal

theorem univariateHasMoment_def (d : PMF ℕ) (i : ℕ) :
    UnivariateHasMoment d i = Summable (fun l : ℕ ↦ (l : ℝ) ^ i * (d l).toReal) := by rfl

@[simp]
theorem univariateHasMoment_iff {d : PMF ℕ} {i : ℕ} :
    UnivariateHasMoment d i ↔ Summable (fun l : ℕ ↦ (l : ℝ) ^ i * (d l).toReal) := by rfl

/-- The `i`-th raw moment `μ_i = ∑'_l l^i d(l)` of a univariate degree distribution. -/
noncomputable def univariateMoment (d : PMF ℕ) (i : ℕ) : ℝ :=
  ∑' l : ℕ, (l : ℝ) ^ i * (d l).toReal

theorem univariateMoment_def (d : PMF ℕ) :
    univariateMoment d = fun (i : ℕ) ↦ ∑' l : ℕ, (l : ℝ) ^ i * (d l).toReal := by rfl

@[simp]
theorem univariateMoment_apply (d : PMF ℕ) (i : ℕ) :
    univariateMoment d i = ∑' l : ℕ, (l : ℝ) ^ i * (d l).toReal := by rfl

/-! ### Generating Functions and Biased / Excess Degree Laws -/

/-- Complex bivariate degree generating function `U(z, w) = ∑'_{n,k} u(n,k) z^n w^k`. -/
noncomputable def bivariatePGFComplex (u : PMF (ℕ × ℕ)) (z w : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, ((u p).toReal : ℂ) * z ^ p.1 * w ^ p.2

theorem bivariatePGFComplex_def (u : PMF (ℕ × ℕ)) :
    bivariatePGFComplex u =
      fun (z w : ℂ) ↦ ∑' p : ℕ × ℕ, ((u p).toReal : ℂ) * z ^ p.1 * w ^ p.2 := by rfl

@[simp]
theorem bivariatePGFComplex_apply (u : PMF (ℕ × ℕ)) (z w : ℂ) :
    bivariatePGFComplex u z w =
      ∑' p : ℕ × ℕ, ((u p).toReal : ℂ) * z ^ p.1 * w ^ p.2 := by rfl

/-- Real bivariate degree generating function `U(z, w) = ∑'_{n,k} u(n,k) z^n w^k`. -/
noncomputable def bivariatePGF (u : PMF (ℕ × ℕ)) (z w : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (u p).toReal * z ^ p.1 * w ^ p.2

theorem bivariatePGF_def (u : PMF (ℕ × ℕ)) :
    bivariatePGF u = fun (z w : ℝ) ↦ ∑' p : ℕ × ℕ, (u p).toReal * z ^ p.1 * w ^ p.2 := by rfl

@[simp]
theorem bivariatePGF_apply (u : PMF (ℕ × ℕ)) (z w : ℝ) :
    bivariatePGF u z w = ∑' p : ℕ × ℕ, (u p).toReal * z ^ p.1 * w ^ p.2 := by rfl

/-- Size-biased in-degree mass `u_in(n, k) = (n / μ_{1,0}) u(n, k)` of the terminal
vertex of a uniformly sampled directed edge. -/
noncomputable def inBiasedMass (u : PMF (ℕ × ℕ)) (n k : ℕ) : ℝ :=
  (n : ℝ) / moment u 1 0 * probMass u n k

theorem inBiasedMass_def (u : PMF (ℕ × ℕ)) :
    inBiasedMass u = fun (n k : ℕ) ↦ (n : ℝ) / moment u 1 0 * probMass u n k := by rfl

@[simp]
theorem inBiasedMass_apply (u : PMF (ℕ × ℕ)) (n k : ℕ) :
    inBiasedMass u n k = (n : ℝ) / moment u 1 0 * probMass u n k := by rfl

/-- Size-biased out-degree mass `u_out(n, k) = (k / μ_{0,1}) u(n, k)` of the initial
vertex of a uniformly sampled directed edge. -/
noncomputable def outBiasedMass (u : PMF (ℕ × ℕ)) (n k : ℕ) : ℝ :=
  (k : ℝ) / moment u 0 1 * probMass u n k

theorem outBiasedMass_def (u : PMF (ℕ × ℕ)) :
    outBiasedMass u = fun (n k : ℕ) ↦ (k : ℝ) / moment u 0 1 * probMass u n k := by rfl

@[simp]
theorem outBiasedMass_apply (u : PMF (ℕ × ℕ)) (n k : ℕ) :
    outBiasedMass u n k = (k : ℝ) / moment u 0 1 * probMass u n k := by rfl

private theorem hasSum_excess_in_ennreal {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) :
    HasSum (fun p : ℕ × ℕ ↦
      ENNReal.ofReal (((p.1 + 1 : ℕ) : ℝ) / moment u 1 0 * probMass u (p.1 + 1) p.2)) 1 := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hab
    exact Prod.ext hab.1 hab.2
  have hshift : HasSum (fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) ^ 1 * (p.2 : ℝ) ^ 0 * (u (p.1 + 1, p.2)).toReal) (moment u 1 0) := by
    refine (hinj.hasSum_iff ?_).mpr h₁.hasSum
    intro q hq
    rcases q with ⟨_ | m, k⟩
    · simp
    · exact False.elim (hq ⟨(m, k), rfl⟩)
  have hreal : HasSum (fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) / moment u 1 0 * probMass u (p.1 + 1) p.2) 1 := by
    have hmul := hshift.mul_left (moment u 1 0)⁻¹
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    refine hmul.congr_fun fun p ↦ ?_
    simp [probMass, div_eq_mul_inv]
    ring
  have hnn : ∀ p : ℕ × ℕ,
      0 ≤ ((p.1 + 1 : ℕ) : ℝ) / moment u 1 0 * probMass u (p.1 + 1) p.2 := fun p ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) (probMass_nonneg u _ _)
  rw [CompleteLattice.summable.hasSum_iff,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]

private theorem hasSum_excess_out_ennreal {u : PMF (ℕ × ℕ)}
    (h₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) :
    HasSum (fun p : ℕ × ℕ ↦
      ENNReal.ofReal (((p.2 + 1 : ℕ) : ℝ) / moment u 0 1 * probMass u p.1 (p.2 + 1))) 1 := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hab
    exact Prod.ext hab.1 hab.2
  have hshift : HasSum (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ 0 * ((p.2 + 1 : ℕ) : ℝ) ^ 1 * (u (p.1, p.2 + 1)).toReal) (moment u 0 1) := by
    refine (hinj.hasSum_iff ?_).mpr h₁.hasSum
    intro q hq
    rcases q with ⟨n, _ | m⟩
    · simp
    · exact False.elim (hq ⟨(n, m), rfl⟩)
  have hreal : HasSum (fun p : ℕ × ℕ ↦
      ((p.2 + 1 : ℕ) : ℝ) / moment u 0 1 * probMass u p.1 (p.2 + 1)) 1 := by
    have hmul := hshift.mul_left (moment u 0 1)⁻¹
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    refine hmul.congr_fun fun p ↦ ?_
    simp [probMass, div_eq_mul_inv]
    ring
  have hnn : ∀ p : ℕ × ℕ,
      0 ≤ ((p.2 + 1 : ℕ) : ℝ) / moment u 0 1 * probMass u p.1 (p.2 + 1) := fun p ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) (probMass_nonneg u _ _)
  rw [CompleteLattice.summable.hasSum_iff,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]

/-- Excess degree distribution `((n + 1) / μ_{1,0}) u(n + 1, k)` on `(n, k)` of the
remaining `(in, out)`-edges at the terminal vertex of a randomly chosen edge. -/
noncomputable def excessInDegreePMF (u : PMF (ℕ × ℕ))
    (h₁ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) : PMF (ℕ × ℕ) :=
  ⟨fun p ↦ ENNReal.ofReal (((p.1 + 1 : ℕ) : ℝ) / moment u 1 0 * probMass u (p.1 + 1) p.2),
    hasSum_excess_in_ennreal h₁ hpos⟩

@[simp]
theorem probMass_excessInDegreePMF (u : PMF (ℕ × ℕ))
    (h₁ : HasMoment u 1 0) (hpos : 0 < moment u 1 0) (n k : ℕ) :
    probMass (excessInDegreePMF u h₁ hpos) n k =
      ((n + 1 : ℕ) : ℝ) / moment u 1 0 * probMass u (n + 1) k := by
  simp only [probMass, excessInDegreePMF]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Excess degree distribution `((k + 1) / μ_{0,1}) u(n, k + 1)` on `(n, k)` of the
remaining `(in, out)`-edges at the initial vertex of a randomly chosen edge. -/
noncomputable def excessOutDegreePMF (u : PMF (ℕ × ℕ))
    (h₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) : PMF (ℕ × ℕ) :=
  ⟨fun p ↦ ENNReal.ofReal (((p.2 + 1 : ℕ) : ℝ) / moment u 0 1 * probMass u p.1 (p.2 + 1)),
    hasSum_excess_out_ennreal h₁ hpos⟩

@[simp]
theorem probMass_excessOutDegreePMF (u : PMF (ℕ × ℕ))
    (h₁ : HasMoment u 0 1) (hpos : 0 < moment u 0 1) (n k : ℕ) :
    probMass (excessOutDegreePMF u h₁ hpos) n k =
      ((k + 1 : ℕ) : ℝ) / moment u 0 1 * probMass u n (k + 1) := by
  simp only [probMass, excessOutDegreePMF]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Excess in-degree generating function `U_in(z, w) = μ_{1,0}⁻¹ ∂_z U(z, w)`. -/
noncomputable def inBiasedPGF (u : PMF (ℕ × ℕ)) (z w : ℝ) : ℝ :=
  (moment u 1 0)⁻¹ *
    ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) * probMass u (p.1 + 1) p.2 * z ^ p.1 * w ^ p.2

theorem inBiasedPGF_def (u : PMF (ℕ × ℕ)) :
    inBiasedPGF u = fun (z w : ℝ) ↦ (moment u 1 0)⁻¹ *
      ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) * probMass u (p.1 + 1) p.2 * z ^ p.1 * w ^ p.2 := by
  rfl

@[simp]
theorem inBiasedPGF_apply (u : PMF (ℕ × ℕ)) (z w : ℝ) :
    inBiasedPGF u z w = (moment u 1 0)⁻¹ *
      ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) * probMass u (p.1 + 1) p.2 * z ^ p.1 * w ^ p.2 := by
  rfl

/-- Excess out-degree generating function `U_out(z, w) = μ_{0,1}⁻¹ ∂_w U(z, w)`. -/
noncomputable def outBiasedPGF (u : PMF (ℕ × ℕ)) (z w : ℝ) : ℝ :=
  (moment u 0 1)⁻¹ *
    ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ) * probMass u p.1 (p.2 + 1) * z ^ p.1 * w ^ p.2

theorem outBiasedPGF_def (u : PMF (ℕ × ℕ)) :
    outBiasedPGF u = fun (z w : ℝ) ↦ (moment u 0 1)⁻¹ *
      ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ) * probMass u p.1 (p.2 + 1) * z ^ p.1 * w ^ p.2 := by
  rfl

@[simp]
theorem outBiasedPGF_apply (u : PMF (ℕ × ℕ)) (z w : ℝ) :
    outBiasedPGF u z w = (moment u 0 1)⁻¹ *
      ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ) * probMass u p.1 (p.2 + 1) * z ^ p.1 * w ^ p.2 := by
  rfl

/-! ### Weak-Component Generating Functions and Moment Criteria -/

/-- One-step fixed-point operator `(x, y) ↦ (z U_out(x, y), z U_in(x, y))` for the
two-type weak-component branching exploration. -/
noncomputable def weakPGFStep (u : PMF (ℕ × ℕ)) (z : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (z * outBiasedPGF u xy.1 xy.2, z * inBiasedPGF u xy.1 xy.2)

theorem weakPGFStep_def (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakPGFStep u z = fun xy ↦ (z * outBiasedPGF u xy.1 xy.2, z * inBiasedPGF u xy.1 xy.2) := by
  rfl

theorem weakPGFStep_apply (u : PMF (ℕ × ℕ)) (z : ℝ) (xy : ℝ × ℝ) :
    weakPGFStep u z xy = (z * outBiasedPGF u xy.1 xy.2, z * inBiasedPGF u xy.1 xy.2) := by
  rfl

@[simp]
theorem weakPGFStep_fst (u : PMF (ℕ × ℕ)) (z : ℝ) (xy : ℝ × ℝ) :
    (weakPGFStep u z xy).1 = z * outBiasedPGF u xy.1 xy.2 := by rfl

@[simp]
theorem weakPGFStep_snd (u : PMF (ℕ × ℕ)) (z : ℝ) (xy : ℝ × ℝ) :
    (weakPGFStep u z xy).2 = z * inBiasedPGF u xy.1 xy.2 := by rfl

/-- Depth-`d` truncation of `W_out(z)` starting from `(0, 0)`. -/
noncomputable def weakOutPGFDepth (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) : ℝ :=
  ((weakPGFStep u z)^[d] (0, 0)).1

theorem weakOutPGFDepth_def (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) :
    weakOutPGFDepth u d z = ((weakPGFStep u z)^[d] (0, 0)).1 := by rfl

/-- Depth-`d` truncation of `W_in(z)` starting from `(0, 0)`. -/
noncomputable def weakInPGFDepth (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) : ℝ :=
  ((weakPGFStep u z)^[d] (0, 0)).2

theorem weakInPGFDepth_def (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) :
    weakInPGFDepth u d z = ((weakPGFStep u z)^[d] (0, 0)).2 := by rfl

@[simp]
theorem weakOutPGFDepth_zero (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakOutPGFDepth u 0 z = 0 := by rfl

@[simp]
theorem weakInPGFDepth_zero (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakInPGFDepth u 0 z = 0 := by rfl

theorem weakOutPGFDepth_succ (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) :
    weakOutPGFDepth u (d + 1) z =
      z * outBiasedPGF u (weakOutPGFDepth u d z) (weakInPGFDepth u d z) := by
  simp [weakOutPGFDepth, weakInPGFDepth, Function.iterate_succ_apply']

theorem weakInPGFDepth_succ (u : PMF (ℕ × ℕ)) (d : ℕ) (z : ℝ) :
    weakInPGFDepth u (d + 1) z =
      z * inBiasedPGF u (weakOutPGFDepth u d z) (weakInPGFDepth u d z) := by
  simp [weakOutPGFDepth, weakInPGFDepth, Function.iterate_succ_apply']

/-- Generating function `W_out(z)` of finite weak-component sizes reached by
following a randomly sampled directed edge backwards. -/
noncomputable def weakOutPGF (u : PMF (ℕ × ℕ)) (z : ℝ) : ℝ :=
  ⨆ d : ℕ, weakOutPGFDepth u d z

theorem weakOutPGF_def (u : PMF (ℕ × ℕ)) :
    weakOutPGF u = fun z ↦ ⨆ d : ℕ, weakOutPGFDepth u d z := by rfl

theorem weakOutPGF_apply (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakOutPGF u z = ⨆ d : ℕ, weakOutPGFDepth u d z := by rfl

/-- Generating function `W_in(z)` of finite weak-component sizes reached by
following a randomly sampled directed edge forwards. -/
noncomputable def weakInPGF (u : PMF (ℕ × ℕ)) (z : ℝ) : ℝ :=
  ⨆ d : ℕ, weakInPGFDepth u d z

theorem weakInPGF_def (u : PMF (ℕ × ℕ)) :
    weakInPGF u = fun z ↦ ⨆ d : ℕ, weakInPGFDepth u d z := by rfl

theorem weakInPGF_apply (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakInPGF u z = ⨆ d : ℕ, weakInPGFDepth u d z := by rfl

/-- Generating function `W(z) = z U(W_out(z), W_in(z))` of finite weak-component
sizes containing a uniformly sampled vertex. -/
noncomputable def weakPGF (u : PMF (ℕ × ℕ)) (z : ℝ) : ℝ :=
  z * bivariatePGF u (weakOutPGF u z) (weakInPGF u z)

theorem weakPGF_def (u : PMF (ℕ × ℕ)) :
    weakPGF u = fun z ↦ z * bivariatePGF u (weakOutPGF u z) (weakInPGF u z) := by rfl

@[simp]
theorem weakPGF_apply (u : PMF (ℕ × ℕ)) (z : ℝ) :
    weakPGF u z = z * bivariatePGF u (weakOutPGF u z) (weakInPGF u z) := by rfl

/-- Asymptotic survival fraction `1 - W(1)` of vertices belonging to the giant
weak component in the local branching limit. -/
noncomputable def giantWeakFraction (u : PMF (ℕ × ℕ)) : ℝ :=
  1 - weakPGF u 1

theorem giantWeakFraction_def (u : PMF (ℕ × ℕ)) :
    giantWeakFraction u = 1 - weakPGF u 1 := by rfl

/-- Moment combination `A = 2 μ μ_{1,1} - μ μ_{0,2} - μ μ_{2,0} + μ_{0,2} μ_{2,0} - μ_{1,1}^2`
governing weak-component criticality when `μ_{1,1} ≤ μ`. -/
noncomputable def weakCriterionParam (u : PMF (ℕ × ℕ)) : ℝ :=
  let μ := meanDegree u
  2 * μ * moment u 1 1 - μ * moment u 0 2 - μ * moment u 2 0 +
    moment u 0 2 * moment u 2 0 - moment u 1 1 ^ 2

theorem weakCriterionParam_def (u : PMF (ℕ × ℕ)) :
    weakCriterionParam u =
      2 * meanDegree u * moment u 1 1 - meanDegree u * moment u 0 2 -
        meanDegree u * moment u 2 0 + moment u 0 2 * moment u 2 0 - moment u 1 1 ^ 2 := by
  rfl

/-- Numerator `N_1 = μ μ_{0,1} - μ_{1,1} μ_{0,1} + (μ_{0,2} - μ_{0,1}) μ_{1,0}`
for the left-derivative `W'_out(1^-)`. -/
noncomputable def weakNumeratorOut (u : PMF (ℕ × ℕ)) : ℝ :=
  meanDegree u * moment u 0 1 - moment u 1 1 * moment u 0 1 +
    (moment u 0 2 - moment u 0 1) * moment u 1 0

theorem weakNumeratorOut_def (u : PMF (ℕ × ℕ)) :
    weakNumeratorOut u =
      meanDegree u * moment u 0 1 - moment u 1 1 * moment u 0 1 +
        (moment u 0 2 - moment u 0 1) * moment u 1 0 := by rfl

/-- Numerator `N_2 = μ μ_{1,0} - μ_{1,1} μ_{1,0} + (μ_{2,0} - μ_{1,0}) μ_{0,1}`
for the left-derivative `W'_in(1^-)`. -/
noncomputable def weakNumeratorIn (u : PMF (ℕ × ℕ)) : ℝ :=
  meanDegree u * moment u 1 0 - moment u 1 1 * moment u 1 0 +
    (moment u 2 0 - moment u 1 0) * moment u 0 1

theorem weakNumeratorIn_def (u : PMF (ℕ × ℕ)) :
    weakNumeratorIn u =
      meanDegree u * moment u 1 0 - moment u 1 1 * moment u 1 0 +
        (moment u 2 0 - moment u 1 0) * moment u 0 1 := by rfl

/-- Perron-Frobenius spectral radius `(μ_{1,1} + √((μ_{0,2} - μ)(μ_{2,0} - μ))) / μ`
of the two-type excess-degree mean offspring matrix. -/
noncomputable def branchingSpectralRadius (u : PMF (ℕ × ℕ)) : ℝ :=
  (moment u 1 1 +
    Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u))) /
    meanDegree u

theorem branchingSpectralRadius_def (u : PMF (ℕ × ℕ)) :
    branchingSpectralRadius u =
      (moment u 1 1 +
        Real.sqrt ((moment u 0 2 - meanDegree u) * (moment u 2 0 - meanDegree u))) /
        meanDegree u := by rfl

/-- Newman-Strogatz-Watts parameter `μ_{1,1} - μ` for existence of a giant
in-component (and giant out-component). -/
noncomputable def inOutCriterionParam (u : PMF (ℕ × ℕ)) : ℝ :=
  moment u 1 1 - meanDegree u

theorem inOutCriterionParam_def (u : PMF (ℕ × ℕ)) :
    inOutCriterionParam u = moment u 1 1 - meanDegree u := by rfl

/-- Molloy-Reed parameter `μ_2 - 2 μ_1` for undirected giant-component existence. -/
noncomputable def molloyReedParam (d : PMF ℕ) : ℝ :=
  univariateMoment d 2 - 2 * univariateMoment d 1

theorem molloyReedParam_def (d : PMF ℕ) :
    molloyReedParam d = univariateMoment d 2 - 2 * univariateMoment d 1 := by rfl

end Papers.arxiv_1607_03793
