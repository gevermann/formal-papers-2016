module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Euclidean Polynomial Spaces, Jet Agreement, and Induced Pushforwards

This file develops Euclidean multi-index calculus, polynomial map spaces
$\mathcal{P}_{\mathbb{R}^d, W}^{0, j}$, order-$k$ agreement of smooth maps, Taylor polynomial
approximations $\mathrm{Tay}_x^j(f)$, truncated polynomial composition, and the induced polynomial
pushforward $\omega_*(P) = \mathrm{Tay}_0^j(\omega \circ P)$ needed for frame-bundle prolongation
of smooth actions.

## Main declarations

- `Papers.arxiv_1608_06595.MultiIndexLe`, `Papers.arxiv_1608_06595.multiFactorial`,
  `Papers.arxiv_1608_06595.multiMonomial`,
  `Papers.arxiv_1608_06595.multiIndexWord`, `Papers.arxiv_1608_06595.multiIndexPartial`:
  multi-indices of total order at most `j`,
  multi-index factorials, monomials, and iterated partial derivatives on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_1608_06595.PolyMap`, `Papers.arxiv_1608_06595.PolyMap.eval`,
  `Papers.arxiv_1608_06595.PolyMap.coeffEquiv`, `Papers.arxiv_1608_06595.PolyMap.id`,
  `Papers.arxiv_1608_06595.PolyMap.linearPart`, `Papers.arxiv_1608_06595.PolyMap.polyComp`:
  finite-dimensional normed space of
  polynomial maps of degree at most `j`, evaluation, linear part, and truncated composition.
- `Papers.arxiv_1608_06595.AgreeToOrderEuclid`,
  `Papers.arxiv_1608_06595.agreeToOrderEuclid_iff_multiIndexPartial`,
  `Papers.arxiv_1608_06595.AgreeToOrderEuclid.comp_left`,
  `Papers.arxiv_1608_06595.AgreeToOrderEuclid.comp_right`:
  order-`k` agreement of maps between normed spaces and its chain rules.
- `Papers.arxiv_1608_06595.taylorPolyMap`, `Papers.arxiv_1608_06595.taylorPolyMap_eval`,
  `Papers.arxiv_1608_06595.taylorPolyMap_agreeToOrder`,
  `Papers.arxiv_1608_06595.taylorPolyMap_unique`,
  `Papers.arxiv_1608_06595.contDiffOn_taylorPolyMap`: Taylor polynomial
  approximation of order `j` at a point `x`.

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 2 (lines 378–478): multi-index notation, order-$k$ agreement
    (`Papers.arxiv_1608_06595.AgreeToOrderEuclid`), polynomial spaces
    (`Papers.arxiv_1608_06595.PolyMap`), Taylor polynomials
    (`Papers.arxiv_1608_06595.taylorPolyMap`), linear part
    (`Papers.arxiv_1608_06595.PolyMap.linearPart`), and invertible
    linear-part locus (`Papers.arxiv_1608_06595.PolyMap.isOpen_isInvertible_linearPart`).

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Set Topology
open scoped ContDiff BigOperators

/-! ### Multi-indices, factorials, monomials, and partial derivatives -/

section MultiIndex

/-- Multi-indices `α : Fin d → ℕ` of total order `∑ i, α i ≤ j`. -/
abbrev MultiIndexLe (d j : ℕ) : Type := { α : Fin d → ℕ // ∑ i, α i ≤ j }

namespace MultiIndexLe

/-- The zero multi-index in `MultiIndexLe d j`. -/
@[expose]
def zero (d j : ℕ) : MultiIndexLe d j := ⟨0, by simp⟩

@[simp]
theorem zero_val (d j : ℕ) : (zero d j).1 = 0 := rfl

instance instFintype (d j : ℕ) : Fintype (MultiIndexLe d j) :=
  let e : MultiIndexLe d j ≃ { f : Fin d → Fin (j + 1) // ∑ i, (f i).1 ≤ j } :=
    { toFun := fun α ↦ ⟨fun i ↦
        ⟨α.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.2)⟩, α.2⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2⟩
      left_inv := fun α ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl }
  Fintype.ofEquiv _ e.symm

end MultiIndexLe

/-- The multi-index factorial `α! = ∏ i, (α i)!`. -/
@[expose]
def multiFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ i : Fin d, (α i).factorial

theorem multiFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiFactorial α = ∏ i : Fin d, (α i).factorial := rfl

@[simp] theorem multiFactorial_zero (d : ℕ) : multiFactorial (0 : Fin d → ℕ) = 1 := by
  simp [multiFactorial]

theorem multiFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

theorem multiFactorial_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiFactorial α ≠ 0 :=
  (multiFactorial_pos α).ne'

/-- The multi-index monomial `x ^ α = ∏ i, (x i) ^ (α i)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def multiMonomial {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (x i) ^ (α i)

theorem multiMonomial_def {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multiMonomial α x = ∏ i : Fin d, (x i) ^ (α i) := rfl

@[simp] theorem multiMonomial_zero_index {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    multiMonomial (0 : Fin d → ℕ) x = 1 := by simp [multiMonomial]

theorem multiMonomial_zero_point {d : ℕ} (α : Fin d → ℕ) :
    multiMonomial α (0 : EuclideanSpace ℝ (Fin d)) = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! hc; exact hα (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem multiMonomial_single {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    multiMonomial (Pi.single i 1) x = x i := by
  classical
  rw [multiMonomial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem contDiff_multiMonomial {d : ℕ} (α : Fin d → ℕ) : ContDiff ℝ ∞ (multiMonomial α) :=
  contDiff_prod fun i _ ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).pow (α i)

/-- The canonical coordinate word associated to a multi-index `α : Fin d → ℕ`, repeating each
coordinate `i` exactly `α i` times. -/
@[expose]
def multiIndexWord {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) i

theorem multiIndexWord_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexWord α = (List.finRange d).flatMap fun i ↦ List.replicate (α i) i := rfl

@[simp]
theorem length_multiIndexWord {d : ℕ} (α : Fin d → ℕ) :
    (multiIndexWord α).length = ∑ i : Fin d, α i := by
  simp only [multiIndexWord, List.length_flatMap, List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

@[simp] theorem multiIndexWord_zero (d : ℕ) : multiIndexWord (0 : Fin d → ℕ) = [] := by
  simp [multiIndexWord]

private theorem count_multiIndexWord {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (multiIndexWord α).count i = α i := by
  simp only [multiIndexWord, List.count_flatMap]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [List.count_replicate, hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem multiIndexWord_add_perm {d : ℕ} (α β : Fin d → ℕ) :
    (multiIndexWord (α + β)).Perm (multiIndexWord α ++ multiIndexWord β) :=
  List.perm_iff_count.mpr fun i ↦ by
    rw [List.count_append, count_multiIndexWord, count_multiIndexWord, count_multiIndexWord,
      Pi.add_apply]

/-- The mixed partial derivative `∂^α f` of a function `f : EuclideanSpace ℝ (Fin d) → W` along
the multi-index `α : Fin d → ℕ`, defined via `TauCeti.coordinateDeriv`. -/
@[expose]
noncomputable def multiIndexPartial {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → W) : EuclideanSpace ℝ (Fin d) → W :=
  TauCeti.coordinateDeriv (multiIndexWord α) f

theorem multiIndexPartial_def {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → W) :
    multiIndexPartial α f = TauCeti.coordinateDeriv (multiIndexWord α) f := rfl

section MultiIndexPartialAPI

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

@[simp] theorem multiIndexPartial_zero_index (f : EuclideanSpace ℝ (Fin d) → W) :
    multiIndexPartial (0 : Fin d → ℕ) f = f := by simp [multiIndexPartial]
@[simp] theorem multiIndexPartial_zero_fun (α : Fin d → ℕ) :
    multiIndexPartial α (0 : EuclideanSpace ℝ (Fin d) → W) = 0 := by simp [multiIndexPartial]
@[simp] theorem multiIndexPartial_fun_zero (α : Fin d → ℕ) :
    multiIndexPartial α (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : W)) = 0 :=
  multiIndexPartial_zero_fun α
@[simp] theorem multiIndexPartial_const_smul (α : Fin d → ℕ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → W) :
    multiIndexPartial α (c • f) = c • multiIndexPartial α f := by simp [multiIndexPartial]
@[simp] theorem multiIndexPartial_neg (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → W) :
    multiIndexPartial α (-f) = -multiIndexPartial α f := by simp [multiIndexPartial]

theorem multiIndexPartial_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) (α : Fin d → ℕ) :
    multiIndexPartial α f x = multiIndexPartial α g x :=
  (h.coordinateDeriv (multiIndexWord α)).eq_of_nhds

private theorem exists_contDiff_eventuallyEq_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hf : ContDiffAt ℝ k f x) :
    ∃ G : EuclideanSpace ℝ (Fin d) → W, ContDiff ℝ k G ∧ f =ᶠ[𝓝 x] G := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
  let c : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ c y • f y, contMDiff_iff_contDiff.mp (contMDiff_of_tsupport fun y hy ↦ ?_), ?_⟩
  · have hyB : y ∈ Metric.ball x δ := lt_of_le_of_lt
      (((tsupport_smul_subset_left c f).trans c.tsupport_eq.le) hy) (half_lt_self hδ0)
    exact ((c.contDiffAt.of_le (by exact_mod_cast le_top)).smul
      ((hfU.contDiffWithinAt (hδ hyB)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyB) fun _ hw ↦ hδ hw))).contMDiffAt
  · filter_upwards [c.eventuallyEq_one] with y hy; simp [hy]

/-- On `C^|α|` functions near `x`, `multiIndexPartial α f x` equals the `|α|`-th Fréchet derivative
evaluated on the standard basis vectors given by `multiIndexWord α`. -/
theorem multiIndexPartial_eq_iteratedFDeriv (α : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) :
    multiIndexPartial α f x = iteratedFDeriv ℝ (multiIndexWord α).length f x
      (fun i ↦ EuclideanSpace.single ((multiIndexWord α).get i) 1) := by
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hf
  rw [multiIndexPartial_congr_of_eventuallyEq hev α, multiIndexPartial_def,
    TauCeti.coordinateDeriv_eq_iteratedFDeriv (multiIndexWord α)
      (by simpa [length_multiIndexWord] using hG) x,
    ← (hev.iteratedFDeriv ℝ (multiIndexWord α).length).eq_of_nhds]

theorem multiIndexPartial_add_apply (α : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x)
    (hg : ContDiffAt ℝ (∑ i, α i : ℕ) g x) :
    multiIndexPartial α (f + g) x = multiIndexPartial α f x + multiIndexPartial α g x := by
  have hfg : ContDiffAt ℝ (∑ i, α i : ℕ) (f + g) x := hf.add hg
  rw [multiIndexPartial_eq_iteratedFDeriv α hfg, multiIndexPartial_eq_iteratedFDeriv α hf,
    multiIndexPartial_eq_iteratedFDeriv α hg,
    iteratedFDeriv_add_apply (by simpa [length_multiIndexWord] using hf)
      (by simpa [length_multiIndexWord] using hg)]; rfl

theorem multiIndexPartial_sub_apply (α : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x)
    (hg : ContDiffAt ℝ (∑ i, α i : ℕ) g x) :
    multiIndexPartial α (f - g) x = multiIndexPartial α f x - multiIndexPartial α g x := by
  have hfg : ContDiffAt ℝ (∑ i, α i : ℕ) (f - g) x := hf.sub hg
  rw [multiIndexPartial_eq_iteratedFDeriv α hfg, multiIndexPartial_eq_iteratedFDeriv α hf,
    multiIndexPartial_eq_iteratedFDeriv α hg,
    iteratedFDeriv_sub_apply (by simpa [length_multiIndexWord] using hf)
      (by simpa [length_multiIndexWord] using hg)]; rfl

theorem multiIndexPartial_sum_apply {ι : Type*} (α : Fin d → ℕ) {s : Finset ι}
    {f : ι → EuclideanSpace ℝ (Fin d) → W} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (∑ k, α k : ℕ) (f i) x) :
    multiIndexPartial α (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, multiIndexPartial α (f i) x := by
  rw [multiIndexPartial_eq_iteratedFDeriv α (ContDiffAt.sum hf),
    iteratedFDeriv_fun_sum_apply (fun i hi ↦ by simpa [length_multiIndexWord] using hf i hi),
    sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (multiIndexPartial_eq_iteratedFDeriv α (hf i hi)).symm

theorem multiIndexPartial_smul_const (α : Fin d → ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ (∑ i, α i : ℕ) φ x) (v : W) :
    multiIndexPartial α (fun y ↦ φ y • v) x = multiIndexPartial α φ x • v := by
  let L : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hφ
  have hev' : (fun y ↦ φ y • v) =ᶠ[𝓝 x] L ∘ G := by filter_upwards [hev] with y hy; simp [L, hy]
  rw [multiIndexPartial_congr_of_eventuallyEq hev' α, multiIndexPartial_congr_of_eventuallyEq hev α,
    multiIndexPartial_def, multiIndexPartial_def,
    L.coordinateDeriv_comp_left (multiIndexWord α) (by simpa [length_multiIndexWord] using hG) x]
  simp [L]

theorem contDiffOn_multiIndexPartial {f : EuclideanSpace ℝ (Fin d) → W}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (α : Fin d → ℕ) :
    ContDiffOn ℝ ∞ (multiIndexPartial α f) U := by
  rw [multiIndexPartial_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact hf.iteratedFDerivAlong hU _ (by simp)

/-- Composition law `∂^α (∂^β f) x = ∂^(α + β) f x` for functions `C^(|α| + |β|)` near `x`. -/
theorem multiIndexPartial_multiIndexPartial (α β : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ i, α i + ∑ i, β i : ℕ) f x) :
    multiIndexPartial α (multiIndexPartial β f) x = multiIndexPartial (α + β) f x := by
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hf
  have hevβ : multiIndexPartial β f =ᶠ[𝓝 x] multiIndexPartial β G :=
    hev.coordinateDeriv (multiIndexWord β)
  rw [multiIndexPartial_congr_of_eventuallyEq hevβ α,
    multiIndexPartial_congr_of_eventuallyEq hev (α + β),
    multiIndexPartial_def, multiIndexPartial_def, multiIndexPartial_def,
    ← TauCeti.coordinateDeriv_append,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  have hperm := (multiIndexWord_add_perm α β).map (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ))
  have hlen : ((multiIndexWord (α + β)).map fun j : Fin d ↦
      EuclideanSpace.single j (1 : ℝ)).length ≤ ∑ i, α i + ∑ i, β i := by
    simp [Finset.sum_add_distrib]
  have hG' : ContDiff ℝ (∑ i, α i + ∑ i, β i : ℕ) G := by exact_mod_cast hG
  exact (congrFun (hperm.iteratedFDerivAlong_eq hG' (by exact_mod_cast hlen)) x).symm

/-- Shifting by `a` preserves `multiIndexPartial`: `∂^α (fun w ↦ f (w + a)) x = ∂^α f (x + a)`. -/
theorem multiIndexPartial_comp_add (α : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    (hf : ContDiff ℝ ∞ f) (a x : EuclideanSpace ℝ (Fin d)) :
    multiIndexPartial α (fun w ↦ f (w + a)) x = multiIndexPartial α f (x + a) := by
  rw [multiIndexPartial_def, multiIndexPartial_def,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  simpa using TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
    (fun z ↦ (hasFDerivAt_id z).add_const a) hf
    ((multiIndexWord α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)) (by simp) x

end MultiIndexPartialAPI

private theorem fderiv_multiMonomial_single {d : ℕ} (β : Fin d → ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (multiMonomial β) x (EuclideanSpace.single i 1) =
      if β i = 0 then 0 else (β i : ℝ) * multiMonomial (Function.update β i (β i - 1)) x := by
  classical
  have hpow : ∀ j : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j) ^ (β j))
      (((β j : ℝ) * (x j) ^ (β j - 1)) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [smul_smul, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow (β j)
  have hprod := HasFDerivAt.finsetProd fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦ hpow j
  rw [show multiMonomial β = fun y ↦ ∏ j : Fin d, (y j) ^ (β j) from rfl, hprod.fderiv]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, mul_one]
    split_ifs with h0
    · simp [h0]
    · rw [multiMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        show (∏ j ∈ Finset.univ.erase i, (x j) ^ Function.update β i (β i - 1) j) =
          ∏ j ∈ Finset.univ.erase i, (x j) ^ (β j) from
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1],
        Function.update_self]; ring
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem multiIndexPartial_multiMonomial {d : ℕ} (α β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexPartial α (multiMonomial β) x =
      if α ≤ β then ((∏ i : Fin d, (β i).descFactorial (α i) : ℕ) : ℝ) * multiMonomial (β - α) x
      else 0 := by
  classical
  induction hk : ∑ i, α i generalizing α β x with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)
    simp [show (0 : Fin d → ℕ) ≤ β from fun _ ↦ Nat.zero_le _,
      show β - 0 = β from funext fun i ↦ Nat.sub_zero (β i)]
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! hc; simp [hc] at hk
    let α' : Fin d → ℕ := Function.update α i (α i - 1)
    have hα_eq : α = Pi.single i 1 + α' := funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> [ (simp [α']; omega) ; simp [α', hji] ]
    have hα'_sum : ∑ j, α' j = k := by
      have hk' := hk; rw [hα_eq] at hk'
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at hk'; omega
    have hword : multiIndexWord (Pi.single i 1) = [i] := by
      have hlen : (multiIndexWord (Pi.single i 1)).length = 1 := by simp
      rcases h : multiIndexWord (Pi.single i 1) with _ | ⟨a, _ | ⟨b, l'⟩⟩
      · simp [h] at hlen
      · have hc := count_multiIndexWord (Pi.single i 1) i; rw [h] at hc
        simp only [Pi.single_eq_same, List.count_cons, List.count_nil, beq_iff_eq] at hc
        have hai : a = i := by by_contra hne; simp [hne] at hc
        subst hai; rfl
      · simp [h] at hlen
    have hpart : multiIndexPartial α (multiMonomial β) x =
        fderiv ℝ (multiIndexPartial α' (multiMonomial β)) x (EuclideanSpace.single i 1) := by
      rw [hα_eq, ← multiIndexPartial_multiIndexPartial (Pi.single i 1) α'
        ((contDiff_multiMonomial β).contDiffAt.of_le (by simp))]
      simp [multiIndexPartial_def, hword, TauCeti.coordinateDeriv_cons]
    rw [hpart, show multiIndexPartial α' (multiMonomial β) = fun y ↦ if α' ≤ β then
        ((∏ j : Fin d, (β j).descFactorial (α' j) : ℕ) : ℝ) * multiMonomial (β - α') y else 0
      from funext fun y ↦ ih α' β y hα'_sum]
    by_cases hα'β : α' ≤ β
    · simp only [hα'β, ↓reduceIte]
      rw [fderiv_const_mul ((contDiff_multiMonomial (β - α')).differentiable (by simp) x),
        smul_apply, smul_eq_mul, fderiv_multiMonomial_single (β - α') i x]
      by_cases hαβ : α ≤ β
      · have hpos : (β - α') i ≠ 0 := by
          have h1 : α i ≤ β i := hαβ i
          change β i - α' i ≠ 0; simp only [α', Function.update_self]; omega
        simp only [hαβ, hpos, ↓reduceIte]
        have hupd : Function.update (β - α') i ((β - α') i - 1) = β - α := funext fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp only [Function.update_self, Pi.sub_apply, α']; omega
          · simp [α', hji]
        rw [hupd, ← mul_assoc]; congr 1; norm_cast
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ (β j).descFactorial (α j))
            (Finset.mem_univ i),
          show (∏ j ∈ Finset.univ.erase i, (β j).descFactorial (α' j)) =
            ∏ j ∈ Finset.univ.erase i, (β j).descFactorial (α j) from
            Finset.prod_congr rfl fun j hj ↦ by simp [α', (Finset.mem_erase.mp hj).1],
          show (β - α') i = β i - α' i from rfl]
        have hdesc : (β i).descFactorial (α' i) * (β i - α' i) = (β i).descFactorial (α i) := by
          rw [show α i = α' i + 1 from by simp [α']; omega, Nat.descFactorial_succ, mul_comm]
        calc _ = ((β i).descFactorial (α' i) * (β i - α' i)) *
                ∏ j ∈ Finset.univ.erase i, (β j).descFactorial (α j) := by ring
          _ = _ := by rw [hdesc]
      · have hzero : (β - α') i = 0 := by
          have hnot : ¬ (α i ≤ β i) := fun hle ↦ hαβ fun j ↦ by
            rcases eq_or_ne j i with rfl | hji <;> [ exact hle ; simpa [α', hji] using hα'β j ]
          have h1 : α' i ≤ β i := hα'β i
          change β i - α' i = 0; simp only [α', Function.update_self] at h1 ⊢; omega
        simp [hαβ, hzero]
    · have hαβ : ¬ (α ≤ β) := fun h ↦ hα'β fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simp only [α', Function.update_self]; exact (Nat.sub_le _ _).trans (h j)
        · simpa [α', hji] using h j
      simp [hα'β, hαβ]

/-- At the origin `0`, `∂^α (x^β)(0) = α!` if `α = β` and `0` otherwise. -/
theorem multiIndexPartial_multiMonomial_zero {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexPartial α (multiMonomial β) 0 = if α = β then (multiFactorial α : ℝ) else 0 := by
  rw [multiIndexPartial_multiMonomial, multiMonomial_zero_point]
  by_cases hαβ : α = β
  · subst hαβ; simp [show α - α = 0 from funext fun j ↦ Nat.sub_self (α j),
      multiFactorial_def, Nat.descFactorial_self]
  · simp only [hαβ, ↓reduceIte]
    by_cases hle : α ≤ β
    · have hsub : β - α ≠ 0 := fun h ↦ hαβ (funext fun j ↦ by
        have h1 : β j - α j = 0 := congrFun h j; have h2 : α j ≤ β j := hle j; omega)
      simp [hle, hsub]
    · simp [hle]

/-- Vector binomial formula `(x + y)^σ = ∑_{ρ ≤ σ} C(σ, ρ) x^ρ y^(σ - ρ)` in `ℝ^d`. -/
theorem multiMonomial_add {d : ℕ} (σ : Fin d → ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    multiMonomial σ (x + y) =
      ∑ ρ ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (σ i + 1)),
        ((∏ i : Fin d, (σ i).choose (ρ i) : ℕ) : ℝ) *
          multiMonomial ρ x * multiMonomial (σ - ρ) y := by
  simp only [multiMonomial_def, PiLp.add_apply]
  rw [show (∏ i : Fin d, (x i + y i) ^ (σ i)) =
      ∏ i : Fin d, ∑ k ∈ Finset.range (σ i + 1),
        (x i) ^ k * (y i) ^ (σ i - k) * ((σ i).choose k : ℝ) from
      Finset.prod_congr rfl fun i _ ↦ add_pow (x i) (y i) (σ i), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Pi.sub_apply, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

end MultiIndex

/-! ### Polynomial maps `PolyMap d j W` -/

/-- Polynomial maps `EuclideanSpace ℝ (Fin d) → W` of total degree at most `j`, represented
canonically by their multi-index coefficients `coeff : MultiIndexLe d j → W`. -/
@[ext]
structure PolyMap (d j : ℕ) (W : Type*) where
  /-- The coefficient of the monomial `x^α` for `|α| ≤ j`. -/
  coeff : MultiIndexLe d j → W

namespace PolyMap

variable {d j : ℕ} {W : Type*} [NormedAddCommGroup W]

/-- Normed group structure on `PolyMap d j W` induced by the supremum norm on
`MultiIndexLe d j → W`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PolyMap d j W) :=
  let e : PolyMap d j W ≃ (MultiIndexLe d j → W) :=
    { toFun := PolyMap.coeff, invFun := PolyMap.mk
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { toAddCommGroup := e.addCommGroup
    toMetricSpace := MetricSpace.induced e e.injective inferInstance
    norm := fun P ↦ ‖P.coeff‖
    dist_eq := fun P Q ↦ by
      change dist P.coeff Q.coeff = ‖-P.coeff + Q.coeff‖; rw [dist_eq_norm_neg_add] }

@[simp] theorem coeff_zero (α : MultiIndexLe d j) : (0 : PolyMap d j W).coeff α = 0 := rfl
@[simp] theorem coeff_add (P Q : PolyMap d j W) (α : MultiIndexLe d j) :
    (P + Q).coeff α = P.coeff α + Q.coeff α := rfl
@[simp] theorem coeff_sub (P Q : PolyMap d j W) (α : MultiIndexLe d j) :
    (P - Q).coeff α = P.coeff α - Q.coeff α := rfl
@[simp] theorem coeff_neg (P : PolyMap d j W) (α : MultiIndexLe d j) :
    (-P).coeff α = -P.coeff α := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PolyMap d j W) (α : MultiIndexLe d j) :
    (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem norm_def (P : PolyMap d j W) : ‖P‖ = ‖P.coeff‖ := rfl
theorem dist_def (P Q : PolyMap d j W) : dist P Q = dist P.coeff Q.coeff := rfl

variable [NormedSpace ℝ W]

noncomputable instance instNormedSpace : NormedSpace ℝ (PolyMap d j W) where
  smul c P := ⟨c • P.coeff⟩
  one_smul P := PolyMap.ext (one_smul ℝ P.coeff)
  mul_smul a b P := PolyMap.ext (mul_smul a b P.coeff)
  smul_zero a := PolyMap.ext (smul_zero a)
  smul_add a P Q := PolyMap.ext (smul_add a P.coeff Q.coeff)
  add_smul a b P := PolyMap.ext (add_smul a b P.coeff)
  zero_smul P := PolyMap.ext (zero_smul ℝ P.coeff)
  norm_smul_le c P := norm_smul_le c P.coeff

@[simp] theorem coeff_smul (c : ℝ) (P : PolyMap d j W) (α : MultiIndexLe d j) :
    (c • P).coeff α = c • P.coeff α := rfl

/-- Canonical isometric linear equivalence `PolyMap d j W ≃ₗᵢ[ℝ] (MultiIndexLe d j → W)`. -/
@[expose]
noncomputable def coeffEquiv : PolyMap d j W ≃ₗᵢ[ℝ] (MultiIndexLe d j → W) where
  toFun := PolyMap.coeff; invFun := PolyMap.mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp] theorem coeffEquiv_apply (P : PolyMap d j W) :
    (coeffEquiv (d := d) (j := j) (W := W)) P = P.coeff := rfl
@[simp] theorem coeffEquiv_symm_apply (c : MultiIndexLe d j → W) :
    (coeffEquiv (d := d) (j := j) (W := W)).symm c = ⟨c⟩ := rfl

instance instFiniteDimensional [FiniteDimensional ℝ W] : FiniteDimensional ℝ (PolyMap d j W) :=
  (coeffEquiv (d := d) (j := j) (W := W)).symm.toLinearEquiv.finiteDimensional

instance instCompleteSpace [CompleteSpace W] : CompleteSpace (PolyMap d j W) :=
  (completeSpace_congr (e := (coeffEquiv (d := d) (j := j) (W := W)).toEquiv)
    (coeffEquiv (d := d) (j := j) (W := W)).isometry.isUniformEmbedding).mpr inferInstance

/-- Continuous linear map extracting the `α`-th coefficient of a polynomial map. -/
@[expose]
noncomputable def coeffCLM (α : MultiIndexLe d j) : PolyMap d j W →L[ℝ] W :=
  { toLinearMap := ⟨⟨fun P ↦ P.coeff α, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    cont := (continuous_apply α).comp (coeffEquiv (d := d) (j := j) (W := W)).continuous }

@[simp] theorem coeffCLM_apply (α : MultiIndexLe d j) (P : PolyMap d j W) :
    coeffCLM (W := W) α P = P.coeff α := rfl

/-- Evaluation of a polynomial map `P : PolyMap d j W` at a point `x : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def eval (P : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) : W :=
  ∑ α : MultiIndexLe d j, multiMonomial α.1 x • P.coeff α

theorem eval_def (P : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    P.eval x = ∑ α : MultiIndexLe d j, multiMonomial α.1 x • P.coeff α := rfl

@[simp] theorem eval_zero (x : EuclideanSpace ℝ (Fin d)) : (0 : PolyMap d j W).eval x = 0 := by
  simp [eval]
@[simp] theorem eval_add (P Q : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    (P + Q).eval x = P.eval x + Q.eval x := by simp [eval, smul_add, Finset.sum_add_distrib]
@[simp] theorem eval_sub (P Q : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    (P - Q).eval x = P.eval x - Q.eval x := by simp [eval, smul_sub, Finset.sum_sub_distrib]
@[simp] theorem eval_neg (P : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    (-P).eval x = -P.eval x := by simp [eval, Finset.sum_neg_distrib]

@[simp]
theorem eval_smul (c : ℝ) (P : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    (c • P).eval x = c • P.eval x := by
  rw [eval_def, eval_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [coeff_smul, smul_comm]

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → PolyMap d j W)
    (x : EuclideanSpace ℝ (Fin d)) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simp only [eval_def, coeff_sum, Finset.smul_sum]; exact Finset.sum_comm

@[simp]
theorem eval_zero_eq_coeff_zero (P : PolyMap d j W) :
    P.eval 0 = P.coeff (MultiIndexLe.zero d j) := by
  rw [eval_def, Finset.sum_eq_single (MultiIndexLe.zero d j)]
  · simp
  · intro α _ hα; simp [multiMonomial_zero_point, show α.1 ≠ 0 from fun h ↦ hα (Subtype.ext h)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Evaluation at a fixed point `x` as a continuous linear map `PolyMap d j W →L[ℝ] W`. -/
@[expose]
noncomputable def evalCLM (x : EuclideanSpace ℝ (Fin d)) : PolyMap d j W →L[ℝ] W :=
  ∑ α : MultiIndexLe d j, multiMonomial α.1 x • coeffCLM (W := W) α

@[simp] theorem evalCLM_apply (x : EuclideanSpace ℝ (Fin d)) (P : PolyMap d j W) :
    evalCLM (W := W) x P = P.eval x := by simp [evalCLM, eval]

/-- Every polynomial map `P.eval : EuclideanSpace ℝ (Fin d) → W` is `C^∞`. -/
theorem contDiff (P : PolyMap d j W) : ContDiff ℝ ∞ P.eval :=
  ContDiff.sum fun α _ ↦ (contDiff_multiMonomial α.1).smul contDiff_const

/-- Joint smoothness of `(P, x) ↦ P.eval x` on `PolyMap d j W × EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_eval_uncurry :
    ContDiff ℝ ∞ (fun p : PolyMap d j W × EuclideanSpace ℝ (Fin d) ↦ p.1.eval p.2) :=
  ContDiff.sum fun α _ ↦
    ((contDiff_multiMonomial α.1).comp contDiff_snd).smul
      ((coeffCLM (W := W) α).contDiff.comp contDiff_fst)

/-- Formula for `∂^α (P.eval)(0)`: it recovers `α! • P.coeff α` for `|α| ≤ j` and vanishes
otherwise. -/
theorem multiIndexPartial_eval_zero (P : PolyMap d j W) (α : Fin d → ℕ) :
    multiIndexPartial α P.eval 0 =
      if h : ∑ i, α i ≤ j then (multiFactorial α : ℝ) • P.coeff ⟨α, h⟩ else 0 := by
  rw [show P.eval = fun y ↦ ∑ β : MultiIndexLe d j, multiMonomial β.1 y • P.coeff β from
    funext P.eval_def, multiIndexPartial_sum_apply α fun β _ ↦
    ((contDiff_multiMonomial β.1).smul contDiff_const).contDiffAt.of_le (by simp)]
  have hterm : ∀ β : MultiIndexLe d j,
      multiIndexPartial α (fun y ↦ multiMonomial β.1 y • P.coeff β) 0 =
        if α = β.1 then (multiFactorial α : ℝ) • P.coeff β else 0 := fun β ↦ by
    rw [multiIndexPartial_smul_const α ((contDiff_multiMonomial β.1).contDiffAt.of_le (by simp)),
      multiIndexPartial_multiMonomial_zero]; split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hα
  · rw [Finset.sum_eq_single ⟨α, hα⟩]
    · simp
    · intro β _ hβα; simp [show α ≠ β.1 from fun h ↦ hβα (Subtype.ext h.symm)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun β _ ↦ by simp [show α ≠ β.1 from fun h ↦ hα (h ▸ β.2)]

/-- Two polynomial maps with the same evaluation function are equal. -/
theorem eval_injective : Function.Injective (eval (d := d) (j := j) (W := W)) := by
  intro P Q hPQ; ext α
  have h1 := congrArg (fun f ↦ multiIndexPartial α.1 f 0) hPQ
  rw [P.multiIndexPartial_eval_zero, Q.multiIndexPartial_eval_zero] at h1
  simp only [α.2, ↓reduceDIte] at h1
  exact smul_right_injective W (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1)) h1

/-- Bilinear pointwise multiplication `P ⊙ y` sending `(P : PolyMap d j ℝ, y : W)` to the
polynomial map `w ↦ P.eval w • y`. -/
@[expose]
def smulVec (P : PolyMap d j ℝ) (y : W) : PolyMap d j W := ⟨fun α ↦ P.coeff α • y⟩

@[simp] theorem smulVec_coeff (P : PolyMap d j ℝ) (y : W) (α : MultiIndexLe d j) :
    (smulVec P y).coeff α = P.coeff α • y := rfl
@[simp] theorem smulVec_zero_right (P : PolyMap d j ℝ) : smulVec P (0 : W) = 0 := by ext α; simp
theorem smulVec_add_right (P : PolyMap d j ℝ) (y₁ y₂ : W) :
    smulVec P (y₁ + y₂) = smulVec P y₁ + smulVec P y₂ := by ext α; simp [smul_add]
theorem smulVec_sub_right (P : PolyMap d j ℝ) (y₁ y₂ : W) :
    smulVec P (y₁ - y₂) = smulVec P y₁ - smulVec P y₂ := by ext α; simp [smul_sub]

@[simp]
theorem smulVec_eval (P : PolyMap d j ℝ) (y : W) (x : EuclideanSpace ℝ (Fin d)) :
    (smulVec P y).eval x = P.eval x • y := by
  rw [eval_def, eval_def, Finset.sum_smul]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [smulVec_coeff, smul_eq_mul, mul_smul]

theorem contDiff_smulVec_uncurry :
    ContDiff ℝ ∞ (fun p : PolyMap d j ℝ × W ↦ smulVec p.1 p.2) := by
  rw [← (coeffEquiv (d := d) (j := j) (W := W)).toContinuousLinearEquiv.comp_contDiff_iff]
  exact contDiff_pi.mpr fun α ↦
    ((coeffCLM (d := d) (j := j) (W := ℝ) α).contDiff.comp contDiff_fst).smul contDiff_snd

/-- The identity polynomial map `id_E ∈ PolyMap d j (EuclideanSpace ℝ (Fin d))` for `1 ≤ j`. -/
@[expose]
noncomputable def id (d j : ℕ) (hj : 1 ≤ j) : PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun α ↦ ∑ i : Fin d,
    if α = ⟨Pi.single i 1, by simpa using hj⟩ then EuclideanSpace.single i 1 else 0⟩

@[simp]
theorem eval_id (d j : ℕ) (hj : 1 ≤ j) : (PolyMap.id d j hj).eval = _root_.id := by
  classical
  funext x; rw [eval_def]
  have hsingle : ∀ i : Fin d, ∑ k : Fin d, (Pi.single i (1 : ℕ) : Fin d → ℕ) k ≤ j := fun i ↦ by
    simpa using hj
  have hterm : ∀ α : MultiIndexLe d j, multiMonomial α.1 x • (PolyMap.id d j hj).coeff α =
      ∑ i : Fin d, if α = ⟨Pi.single i 1, hsingle i⟩ then
        x i • EuclideanSpace.single i 1 else 0 := fun α ↦ by
    simp only [PolyMap.id, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h <;> [ (rw [h, multiMonomial_single]) ; simp ]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin d, (∑ α : MultiIndexLe d j,
      if α = ⟨Pi.single i 1, hsingle i⟩ then x i • EuclideanSpace.single i (1 : ℝ) else 0) =
      x i • EuclideanSpace.single i 1 := fun i ↦ by
    rw [Finset.sum_eq_single ⟨Pi.single i 1, hsingle i⟩]
    · simp
    · intro α _ hα; simp [hα]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hcoord]
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x

@[simp] theorem id_eval_apply (d j : ℕ) (hj : 1 ≤ j) (x : EuclideanSpace ℝ (Fin d)) :
    (PolyMap.id d j hj).eval x = x := by rw [eval_id]; rfl

/-- Constant polynomial map `w ↦ c` as a continuous linear map `W →L[ℝ] PolyMap d j W`. -/
@[expose]
noncomputable def constCLM (d j : ℕ) : W →L[ℝ] PolyMap d j W :=
  (coeffEquiv (d := d) (j := j) (W := W)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α : MultiIndexLe d j ↦
      if α = MultiIndexLe.zero d j then ContinuousLinearMap.id ℝ W else 0)

@[simp]
theorem eval_constCLM (c : W) (x : EuclideanSpace ℝ (Fin d)) :
    (PolyMap.constCLM d j c).eval x = c := by
  rw [eval_def, Finset.sum_eq_single (MultiIndexLe.zero d j)]
  · simp [PolyMap.constCLM]
  · intro α _ hα
    have h0 : (PolyMap.constCLM d j c).coeff α = 0 := by simp [PolyMap.constCLM, hα]
    simp [h0]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Translation polynomial map `T_w(x) = w + x` in `PolyMap d j (EuclideanSpace ℝ (Fin d))` for
`1 ≤ j`. -/
@[expose]
noncomputable def translate (d j : ℕ) (hj : 1 ≤ j) (w : EuclideanSpace ℝ (Fin d)) :
    PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  PolyMap.constCLM d j w + PolyMap.id d j hj

@[simp] theorem eval_translate (d j : ℕ) (hj : 1 ≤ j) (w x : EuclideanSpace ℝ (Fin d)) :
    (PolyMap.translate d j hj w).eval x = w + x := by simp [PolyMap.translate]
@[simp] theorem translate_zero (d j : ℕ) (hj : 1 ≤ j) :
    PolyMap.translate d j hj 0 = PolyMap.id d j hj :=
  PolyMap.eval_injective (by funext x; simp)

theorem contDiff_translate (d j : ℕ) (hj : 1 ≤ j) : ContDiff ℝ ∞ (PolyMap.translate d j hj) :=
  (PolyMap.constCLM d j (W := EuclideanSpace ℝ (Fin d))).contDiff.add contDiff_const

/-- The homogeneous linear part `lin_0^P = DP(0)` of a polynomial map `P`. -/
@[expose]
noncomputable def linearPart (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ P.eval 0

theorem linearPart_def (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    P.linearPart = fderiv ℝ P.eval 0 := rfl

/-- The linear part `P ↦ P.linearPart` is continuous. -/
theorem continuous_linearPart (d j : ℕ) : Continuous (linearPart (d := d) (j := j)) := by
  let L : PolyMap d j (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := linearPart
      map_add' := fun P Q ↦ by
        simp only [linearPart_def]
        rw [show (P + Q).eval = P.eval + Q.eval from funext fun x ↦ eval_add P Q x,
          fderiv_add (P.contDiff.differentiable (by simp) 0)
            (Q.contDiff.differentiable (by simp) 0)]
      map_smul' := fun c P ↦ by
        simp only [linearPart_def, RingHom.id_apply]
        rw [show (c • P).eval = c • P.eval from funext fun x ↦ eval_smul c P x,
          fderiv_const_smul (P.contDiff.differentiable (by simp) 0)] }
  exact L.continuous_of_finiteDimensional

/-- The set of polynomial maps in `PolyMap d j (EuclideanSpace ℝ (Fin d))` whose linear part at `0`
is invertible (`det(lin_0^P) ≠ 0`) is open. -/
theorem isOpen_isInvertible_linearPart (d j : ℕ) :
    IsOpen { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) |
      IsUnit P.linearPart.toLinearMap.det } := by
  have hcont : Continuous fun P : PolyMap d j (EuclideanSpace ℝ (Fin d)) ↦ P.linearPart.det :=
    ContinuousLinearMap.continuous_det.comp (continuous_linearPart d j)
  rw [show { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) | IsUnit P.linearPart.toLinearMap.det } =
      (fun P : PolyMap d j (EuclideanSpace ℝ (Fin d)) ↦ P.linearPart.det) ⁻¹' {0}ᶜ from
      Set.ext fun P ↦ by simp [ContinuousLinearMap.det, isUnit_iff_ne_zero]]
  exact isOpen_compl_singleton.preimage hcont

end PolyMap

/-! ### Order-$k$ agreement of smooth maps on normed spaces -/

section AgreeToOrder

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two maps `f, g : E → F` agree to order `k` at `x ∈ E` if all their iterated Fréchet derivatives
of orders `0 ≤ m ≤ k` coincide at `x`. -/
def AgreeToOrderEuclid (k : ℕ) (x : E) (f g : E → F) : Prop :=
  ∀ m ≤ k, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x

theorem agreeToOrderEuclid_def (k : ℕ) (x : E) (f g : E → F) :
    AgreeToOrderEuclid k x f g ↔ ∀ m ≤ k, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x :=
  Iff.rfl

theorem AgreeToOrderEuclid.refl (k : ℕ) (x : E) (f : E → F) : AgreeToOrderEuclid k x f f :=
  fun _ _ ↦ rfl
theorem AgreeToOrderEuclid.symm {k : ℕ} {x : E} {f g : E → F} (h : AgreeToOrderEuclid k x f g) :
    AgreeToOrderEuclid k x g f := fun m hm ↦ (h m hm).symm
theorem AgreeToOrderEuclid.trans {k : ℕ} {x : E} {f g h : E → F}
    (h1 : AgreeToOrderEuclid k x f g) (h2 : AgreeToOrderEuclid k x g h) :
    AgreeToOrderEuclid k x f h := fun m hm ↦ (h1 m hm).trans (h2 m hm)
theorem AgreeToOrderEuclid.of_le {k l : ℕ} {x : E} {f g : E → F} (h : AgreeToOrderEuclid k x f g)
    (hlk : l ≤ k) : AgreeToOrderEuclid l x f g := fun m hm ↦ h m (hm.trans hlk)

theorem AgreeToOrderEuclid.apply_eq {k : ℕ} {x : E} {f g : E → F}
    (h : AgreeToOrderEuclid k x f g) : f x = g x := by
  simpa using congrArg (fun M : E [×0]→L[ℝ] F ↦ M Fin.elim0) (h 0 (Nat.zero_le k))

theorem agreeToOrderEuclid_zero_iff (x : E) (f g : E → F) :
    AgreeToOrderEuclid 0 x f g ↔ f x = g x := by
  refine ⟨fun h ↦ h.apply_eq, fun h m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; ext v; simp [h]

theorem agreeToOrderEuclid_one_iff (x : E) (f g : E → F) :
    AgreeToOrderEuclid 1 x f g ↔ f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  refine ⟨fun h ↦ ⟨h.apply_eq, ?_⟩, fun ⟨h0, h1⟩ m hm ↦ ?_⟩
  · ext v; simpa [iteratedFDeriv_one_apply] using
      congrArg (fun M : E [×1]→L[ℝ] F ↦ M (fun _ ↦ v)) (h 1 le_rfl)
  · interval_cases m <;> [ (ext v; simp [h0]) ; (ext v; simp [iteratedFDeriv_one_apply, h1]) ]

theorem AgreeToOrderEuclid.congr_of_eventuallyEq {k : ℕ} {x : E} {f₁ f₂ g₁ g₂ : E → F}
    (hf : f₁ =ᶠ[𝓝 x] f₂) (hg : g₁ =ᶠ[𝓝 x] g₂) (h : AgreeToOrderEuclid k x f₁ g₁) :
    AgreeToOrderEuclid k x f₂ g₂ := fun m hm ↦ by
  rw [← (hf.iteratedFDeriv ℝ m).eq_of_nhds, ← (hg.iteratedFDeriv ℝ m).eq_of_nhds]; exact h m hm

theorem AgreeToOrderEuclid.add {k : ℕ} {x : E} {f₁ f₂ g₁ g₂ : E → F}
    (hf₁ : ContDiffAt ℝ k f₁ x) (hf₂ : ContDiffAt ℝ k f₂ x)
    (hg₁ : ContDiffAt ℝ k g₁ x) (hg₂ : ContDiffAt ℝ k g₂ x)
    (h1 : AgreeToOrderEuclid k x f₁ g₁) (h2 : AgreeToOrderEuclid k x f₂ g₂) :
    AgreeToOrderEuclid k x (f₁ + f₂) (g₁ + g₂) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_add_apply (hf₁.of_le hm') (hf₂.of_le hm'),
    iteratedFDeriv_add_apply (hg₁.of_le hm') (hg₂.of_le hm'), h1 m hm, h2 m hm]

theorem AgreeToOrderEuclid.sub {k : ℕ} {x : E} {f₁ f₂ g₁ g₂ : E → F}
    (hf₁ : ContDiffAt ℝ k f₁ x) (hf₂ : ContDiffAt ℝ k f₂ x)
    (hg₁ : ContDiffAt ℝ k g₁ x) (hg₂ : ContDiffAt ℝ k g₂ x)
    (h1 : AgreeToOrderEuclid k x f₁ g₁) (h2 : AgreeToOrderEuclid k x f₂ g₂) :
    AgreeToOrderEuclid k x (f₁ - f₂) (g₁ - g₂) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_sub_apply (hf₁.of_le hm') (hf₂.of_le hm'),
    iteratedFDeriv_sub_apply (hg₁.of_le hm') (hg₂.of_le hm'), h1 m hm, h2 m hm]

theorem AgreeToOrderEuclid.sub_zero_iff {k : ℕ} {x : E} {f g : E → F}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    AgreeToOrderEuclid k x (f - g) 0 ↔ AgreeToOrderEuclid k x f g := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
    have h0 := h m hm
    rw [iteratedFDeriv_sub_apply (hf.of_le hm') (hg.of_le hm'), iteratedFDeriv_zero,
      Pi.zero_apply, sub_eq_zero] at h0; exact h0
  · have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
    rw [iteratedFDeriv_sub_apply (hf.of_le hm') (hg.of_le hm'), iteratedFDeriv_zero,
      Pi.zero_apply, h m hm, sub_self]

theorem AgreeToOrderEuclid.const_smul {k : ℕ} {x : E} {f g : E → F} (c : ℝ)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (h : AgreeToOrderEuclid k x f g) :
    AgreeToOrderEuclid k x (c • f) (c • g) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_const_smul_apply (hf.of_le hm'),
    iteratedFDeriv_const_smul_apply (hg.of_le hm'), h m hm]

theorem AgreeToOrderEuclid.sum {ι : Type*} {s : Finset ι} {k : ℕ} {x : E}
    {f g : ι → E → F} (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x)
    (hg : ∀ i ∈ s, ContDiffAt ℝ k (g i) x) (h : ∀ i ∈ s, AgreeToOrderEuclid k x (f i) (g i)) :
    AgreeToOrderEuclid k x (fun y ↦ ∑ i ∈ s, f i y) (fun y ↦ ∑ i ∈ s, g i y) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_fun_sum_apply fun i hi ↦ (hf i hi).of_le hm',
    iteratedFDeriv_fun_sum_apply fun i hi ↦ (hg i hi).of_le hm']
  exact Finset.sum_congr rfl fun i hi ↦ h i hi m hm

theorem AgreeToOrderEuclid.prodMk {k : ℕ} {x : E} {f₁ f₂ : E → F} {g₁ g₂ : E → G}
    (hf₁ : ContDiffAt ℝ k f₁ x) (hf₂ : ContDiffAt ℝ k f₂ x)
    (hg₁ : ContDiffAt ℝ k g₁ x) (hg₂ : ContDiffAt ℝ k g₂ x)
    (hf : AgreeToOrderEuclid k x f₁ f₂) (hg : AgreeToOrderEuclid k x g₁ g₂) :
    AgreeToOrderEuclid k x (fun y ↦ (f₁ y, g₁ y)) (fun y ↦ (f₂ y, g₂ y)) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_prodMk (hf₁.of_le hm') (hg₁.of_le hm') le_rfl,
    iteratedFDeriv_prodMk (hf₂.of_le hm') (hg₂.of_le hm') le_rfl, hf m hm, hg m hm]

/-- Right-composition chain rule: if `f ~ g [[k, α x]]`, then `f ∘ α ~ g ∘ α [[k, x]]`. -/
theorem AgreeToOrderEuclid.comp_right {k : ℕ} {x : E} {α : E → F} {f g : F → G}
    (hα : ContDiffAt ℝ k α x) (hf : ContDiffAt ℝ k f (α x)) (hg : ContDiffAt ℝ k g (α x))
    (h : AgreeToOrderEuclid k (α x) f g) :
    AgreeToOrderEuclid k x (f ∘ α) (g ∘ α) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  rw [iteratedFDeriv_comp hf hα hm', iteratedFDeriv_comp hg hα hm']
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext v; simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  rw [h c.length (c.length_le.trans hm)]

/-- Left-composition chain rule: if `f ~ g [[k, x]]`, then `ψ ∘ f ~ ψ ∘ g [[k, x]]`. -/
theorem AgreeToOrderEuclid.comp_left {k : ℕ} {x : E} {f g : E → F} {ψ : F → G}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hψ : ContDiffAt ℝ k ψ (f x))
    (h : AgreeToOrderEuclid k x f g) :
    AgreeToOrderEuclid k x (ψ ∘ f) (ψ ∘ g) := fun m hm ↦ by
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
  have hfg : f x = g x := h.apply_eq
  rw [iteratedFDeriv_comp hψ hf hm', iteratedFDeriv_comp (hfg ▸ hψ) hg hm']
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext v; simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries, hfg]
  congr 1; ext j; simp only [OrderedFinpartition.applyOrderedFinpartition_apply]
  rw [h (c.partSize j) ((c.partSize_le j).trans hm)]

/-- Agreement to order `k` at `x ∈ ℝ^d` for `C^k` maps is equivalent to equality of all
multi-index partial derivatives `∂^α` of order `|α| ≤ k` at `x`. -/
theorem agreeToOrderEuclid_iff_multiIndexPartial {d k : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → W} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    AgreeToOrderEuclid k x f g ↔
      ∀ α : MultiIndexLe d k, multiIndexPartial α.1 f x = multiIndexPartial α.1 g x := by
  refine ⟨fun h α ↦ ?_, fun h m hm ↦ ?_⟩
  · have hα_le : ((∑ i, α.1 i : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast α.2
    rw [multiIndexPartial_eq_iteratedFDeriv α.1 (hf.of_le hα_le),
      multiIndexPartial_eq_iteratedFDeriv α.1 (hg.of_le hα_le)]
    exact congrArg (fun M ↦ M fun i ↦ EuclideanSpace.single ((multiIndexWord α.1).get i) 1)
      (h _ (by simpa [length_multiIndexWord] using α.2))
  · have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hm
    obtain ⟨F, hF, hevF⟩ := exists_contDiff_eventuallyEq_of_contDiffAt (hf.of_le hm')
    obtain ⟨G, hG, hevG⟩ := exists_contDiff_eventuallyEq_of_contDiffAt (hg.of_le hm')
    rw [(hevF.iteratedFDeriv ℝ m).eq_of_nhds, (hevG.iteratedFDeriv ℝ m).eq_of_nhds]
    have hbasis : ∀ idx : Fin m → Fin d,
        iteratedFDeriv ℝ m F x (fun i ↦ EuclideanSpace.single (idx i) 1) =
          iteratedFDeriv ℝ m G x (fun i ↦ EuclideanSpace.single (idx i) 1) := by
      intro idx; classical
      let α_fun : Fin d → ℕ := fun j ↦ (List.ofFn idx).count j
      have hsum_α : ∑ j : Fin d, α_fun j = m := by
        have aux : ∀ (l : List (Fin d)), ∑ j : Fin d, l.count j = l.length := fun l ↦ by
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.count_cons, beq_iff_eq, List.length_cons]
            rw [Finset.sum_add_distrib, ih]; simp
        simpa [α_fun] using aux (List.ofFn idx)
      let α : MultiIndexLe d k := ⟨α_fun, hsum_α.le.trans hm⟩
      have hperm_dir := (List.perm_iff_count.mpr fun j ↦ by
        rw [count_multiIndexWord] : (List.ofFn idx).Perm (multiIndexWord α.1)).map
          (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ))
      have hlen_dir : ((List.ofFn idx).map fun j : Fin d ↦
          EuclideanSpace.single j (1 : ℝ)).length ≤ m := by simp
      rw [← TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv idx hF x,
        ← TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv idx hG x,
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        congrFun (hperm_dir.iteratedFDerivAlong_eq (n := (m : ℕ∞ω)) hF
          (by exact_mod_cast hlen_dir)) x,
        congrFun (hperm_dir.iteratedFDerivAlong_eq (n := (m : ℕ∞ω)) hG
          (by exact_mod_cast hlen_dir)) x,
        ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        ← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
      change multiIndexPartial α.1 F x = multiIndexPartial α.1 G x
      rw [← multiIndexPartial_congr_of_eventuallyEq hevF α.1,
        ← multiIndexPartial_congr_of_eventuallyEq hevG α.1]
      exact h α
    ext v
    have hv : v = fun i ↦ ∑ j : Fin d, v i j • EuclideanSpace.single j (1 : ℝ) := funext fun i ↦ by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v i)).symm
    rw [hv, ContinuousMultilinearMap.map_sum_finset, ContinuousMultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      rw [ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ,
        hbasis idx]

/-- Differentiating an `(i + j)`-order agreement to `0` by any multi-index `α` with `|α| ≤ j`
yields an `i`-order agreement to `0`. -/
theorem AgreeToOrderEuclid.multiIndexPartial_zero {d i j : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → W} (hf : ContDiffAt ℝ ((i + j : ℕ) : ℕ∞ω) f x)
    (h : AgreeToOrderEuclid (i + j) x f 0) (α : MultiIndexLe d j) :
    AgreeToOrderEuclid i x (multiIndexPartial α.1 f) 0 := by
  have hpart_cd : ContDiffAt ℝ i (multiIndexPartial α.1 f) x := by
    let k : ℕ := i + j; have hf' : ContDiffAt ℝ k f x := hf
    obtain ⟨U, hU, hfU⟩ := hf'.contDiffOn (m := k) le_rfl (by simp)
    have hint : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
    have hle : (i : ℕ∞ω) + ((multiIndexWord α.1).map fun r : Fin d ↦
        EuclideanSpace.single r (1 : ℝ)).length ≤ k := by
      simp only [List.length_map, length_multiIndexWord]; exact_mod_cast Nat.add_le_add_left α.2 i
    have hcd := (hfU.mono interior_subset).iteratedFDerivAlong isOpen_interior _ hle
    rw [← TauCeti.coordinateDeriv_eq_iteratedFDerivAlong] at hcd
    exact (hcd x hint).contDiffAt (isOpen_interior.mem_nhds hint)
  have h0_cd : ContDiffAt ℝ i (0 : EuclideanSpace ℝ (Fin d) → W) x := contDiffAt_const
  rw [agreeToOrderEuclid_iff_multiIndexPartial hpart_cd h0_cd]
  intro β
  rw [multiIndexPartial_multiIndexPartial β.1 α.1
    (hf.of_le (by exact_mod_cast Nat.add_le_add β.2 α.2))]
  have h0_ij : ContDiffAt ℝ ((i + j : ℕ) : ℕ∞ω) (0 : EuclideanSpace ℝ (Fin d) → W) x :=
    contDiffAt_const
  simpa using (agreeToOrderEuclid_iff_multiIndexPartial hf h0_ij).mp h
    ⟨β.1 + α.1, by simpa [Pi.add_apply, Finset.sum_add_distrib] using Nat.add_le_add β.2 α.2⟩

end AgreeToOrder

/-! ### Taylor polynomial approximation `taylorPolyMap` -/

section TaylorPolyMap

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The shifted monomial polynomial `w ↦ (w - x)^α / α!` as an element of `PolyMap d j ℝ`,
defined by expanding `(w - x)^α` via the vector binomial theorem. -/
@[expose]
noncomputable def shiftedMonomialPoly (d j : ℕ) (α : MultiIndexLe d j)
    (x : EuclideanSpace ℝ (Fin d)) : PolyMap d j ℝ :=
  ⟨fun γ ↦ if γ.1 ≤ α.1 then
      ((multiFactorial α.1 : ℝ)⁻¹ * ((∏ i : Fin d, (α.1 i).choose (γ.1 i) : ℕ) : ℝ)) *
        multiMonomial (α.1 - γ.1) (-x)
    else 0⟩

/-- Evaluation formula for `shiftedMonomialPoly`: it equals `(w - x)^α / α!`. -/
theorem shiftedMonomialPoly_eval (d j : ℕ) (α : MultiIndexLe d j)
    (x w : EuclideanSpace ℝ (Fin d)) :
    (shiftedMonomialPoly d j α x).eval w =
      multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ) := by
  classical
  rw [sub_eq_add_neg, multiMonomial_add, div_eq_inv_mul, Finset.mul_sum, PolyMap.eval_def]
  let S : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ Finset.range (α.1 i + 1)
  have hmem : ∀ γ : Fin d → ℕ, γ ∈ S ↔ γ ≤ α.1 := fun γ ↦ by
    simp [S, Fintype.mem_piFinset, Pi.le_def]
  let f : { γ : Fin d → ℕ // γ ∈ S } → MultiIndexLe d j := fun γ ↦
    ⟨γ.1, (Finset.sum_le_sum fun i _ ↦ (hmem γ.1).mp γ.2 i).trans α.2⟩
  have hfinj : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (fun p : MultiIndexLe d j ↦ p.1) h)
  rw [← Finset.sum_subset (Finset.subset_univ (S.attach.image f))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hfinj h), ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [f, shiftedMonomialPoly, (hmem γ.1).mp γ.2, ↓reduceIte, smul_eq_mul]; ring
  · intro γ _ hnot
    have hle : ¬ (γ.1 ≤ α.1) := fun h ↦
      hnot (Finset.mem_image.mpr ⟨⟨γ.1, (hmem γ.1).mpr h⟩, Finset.mem_attach _ _, rfl⟩)
    simp only [shiftedMonomialPoly, hle, ↓reduceIte, smul_zero]

theorem contDiff_shiftedMonomialPoly (d j : ℕ) (α : MultiIndexLe d j) :
    ContDiff ℝ ∞ (shiftedMonomialPoly d j α) := by
  let e := (PolyMap.coeffEquiv (d := d) (j := j) (W := ℝ)).toContinuousLinearEquiv
  refine e.comp_contDiff_iff.mp (contDiff_pi.mpr fun γ ↦ ?_)
  change ContDiff ℝ ∞ (fun x ↦ (shiftedMonomialPoly d j α x).coeff γ)
  by_cases hle : γ.1 ≤ α.1
  · simp only [shiftedMonomialPoly, hle, ↓reduceIte]
    exact contDiff_const.mul ((contDiff_multiMonomial (α.1 - γ.1)).comp contDiff_neg)
  · simp only [shiftedMonomialPoly, hle, ↓reduceIte]; exact contDiff_const

/-- The order-`j` Taylor polynomial approximation `Tay_x^j(f) ∈ PolyMap d j W` of a map
`f : EuclideanSpace ℝ (Fin d) → W` at `x`. -/
@[expose]
noncomputable def taylorPolyMap (j : ℕ) (f : EuclideanSpace ℝ (Fin d) → W)
    (x : EuclideanSpace ℝ (Fin d)) : PolyMap d j W :=
  ∑ α : MultiIndexLe d j, PolyMap.smulVec (shiftedMonomialPoly d j α x)
    (multiIndexPartial α.1 f x)

theorem taylorPolyMap_def (j : ℕ) (f : EuclideanSpace ℝ (Fin d) → W)
    (x : EuclideanSpace ℝ (Fin d)) :
    taylorPolyMap j f x =
      ∑ α : MultiIndexLe d j, PolyMap.smulVec (shiftedMonomialPoly d j α x)
        (multiIndexPartial α.1 f x) := rfl

/-- Evaluation formula for `taylorPolyMap`:
`(taylorPolyMap j f x).eval w = ∑_{|α| ≤ j} ((w - x)^α / α!) • (∂^α f)(x)`. -/
theorem taylorPolyMap_eval (j : ℕ) (f : EuclideanSpace ℝ (Fin d) → W)
    (x w : EuclideanSpace ℝ (Fin d)) :
    (taylorPolyMap j f x).eval w =
      ∑ α : MultiIndexLe d j,
        (multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ)) • multiIndexPartial α.1 f x := by
  rw [taylorPolyMap_def, PolyMap.eval_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [PolyMap.smulVec_eval, shiftedMonomialPoly_eval]

@[simp]
theorem taylorPolyMap_zero_coeff (j : ℕ) (f : EuclideanSpace ℝ (Fin d) → W)
    (α : MultiIndexLe d j) :
    (taylorPolyMap j f 0).coeff α = (multiFactorial α.1 : ℝ)⁻¹ • multiIndexPartial α.1 f 0 := by
  rw [taylorPolyMap_def, PolyMap.coeff_sum, Finset.sum_eq_single α]
  · simp only [PolyMap.smulVec_coeff, shiftedMonomialPoly, le_rfl, ↓reduceIte, neg_zero,
      Nat.choose_self, Finset.prod_const_one, Nat.cast_one, mul_one]
    rw [show α.1 - α.1 = 0 from funext fun k ↦ Nat.sub_self (α.1 k), multiMonomial_zero_index,
      mul_one]
  · intro β _ hβα
    simp only [PolyMap.smulVec_coeff, shiftedMonomialPoly, neg_zero]
    split_ifs with hle
    · have hne : β.1 - α.1 ≠ 0 := fun hsub ↦ hβα (by
        ext i; have h1 : β.1 i - α.1 i = 0 := congrFun hsub i
        have h2 : α.1 i ≤ β.1 i := hle i; omega)
      simp [multiMonomial_zero_point, hne]
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] theorem taylorPolyMap_zero (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    taylorPolyMap j (0 : EuclideanSpace ℝ (Fin d) → W) x = 0 := by simp [taylorPolyMap_def]

theorem taylorPolyMap_add (j : ℕ) {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    taylorPolyMap j (f + g) x = taylorPolyMap j f x + taylorPolyMap j g x := by
  simp only [taylorPolyMap_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα : ((∑ i, α.1 i : ℕ) : ℕ∞ω) ≤ j := by exact_mod_cast α.2
  rw [multiIndexPartial_add_apply α.1 (hf.of_le hα) (hg.of_le hα), PolyMap.smulVec_add_right]

theorem taylorPolyMap_sub (j : ℕ) {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    taylorPolyMap j (f - g) x = taylorPolyMap j f x - taylorPolyMap j g x := by
  simp only [taylorPolyMap_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα : ((∑ i, α.1 i : ℕ) : ℕ∞ω) ≤ j := by exact_mod_cast α.2
  rw [multiIndexPartial_sub_apply α.1 (hf.of_le hα) (hg.of_le hα), PolyMap.smulVec_sub_right]

/-- The order-`j` Taylor polynomial `taylorPolyMap j f x` agrees with `f` to order `j` at `x`. -/
theorem taylorPolyMap_agreeToOrder (j : ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ j f x) :
    AgreeToOrderEuclid j x (taylorPolyMap j f x).eval f := by
  rw [agreeToOrderEuclid_iff_multiIndexPartial
    ((taylorPolyMap j f x).contDiff.contDiffAt.of_le (by simp)) hf]
  intro β
  rw [show (taylorPolyMap j f x).eval = fun w ↦ ∑ α : MultiIndexLe d j,
      (multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ)) • multiIndexPartial α.1 f x from
    funext fun w ↦ taylorPolyMap_eval j f x w,
    multiIndexPartial_sum_apply β.1 fun α _ ↦
      ((((contDiff_multiMonomial α.1).comp (contDiff_id.sub contDiff_const)).div_const _).smul
        contDiff_const).contDiffAt.of_le (by simp)]
  have hterm : ∀ α : MultiIndexLe d j,
      multiIndexPartial β.1 (fun w ↦
          (multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ)) • multiIndexPartial α.1 f x) x =
        if β = α then multiIndexPartial β.1 f x else 0 := fun α ↦ by
    have hcd : ContDiff ℝ ∞ (fun w ↦ multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ)) :=
      ((contDiff_multiMonomial α.1).comp (contDiff_id.sub contDiff_const)).div_const _
    rw [multiIndexPartial_smul_const β.1 (hcd.contDiffAt.of_le (by simp)),
      show (fun w ↦ multiMonomial α.1 (w - x) / (multiFactorial α.1 : ℝ)) =
        (multiFactorial α.1 : ℝ)⁻¹ • (fun w ↦ multiMonomial α.1 (w + -x)) from
        funext fun w ↦ by simp [div_eq_inv_mul, sub_eq_add_neg],
      multiIndexPartial_const_smul, Pi.smul_apply, smul_eq_mul,
      multiIndexPartial_comp_add β.1 (contDiff_multiMonomial α.1) (-x) x, add_neg_cancel,
      multiIndexPartial_multiMonomial_zero]
    by_cases h1 : β = α
    · subst h1
      have hne : (multiFactorial β.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β.1)
      simp [inv_mul_cancel₀ hne]
    · simp [h1, show β.1 ≠ α.1 from fun h ↦ h1 (Subtype.ext h)]
  simp_rw [hterm]; simp

/-- Uniqueness of the Taylor polynomial: if `P : PolyMap d j W` agrees with `f` to order `j` at `x`,
then `P = taylorPolyMap j f x`. -/
theorem taylorPolyMap_unique (j : ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ j f x)
    {P : PolyMap d j W} (hP : AgreeToOrderEuclid j x P.eval f) :
    P = taylorPolyMap j f x := by
  have hdiff : AgreeToOrderEuclid j x (P - taylorPolyMap j f x).eval 0 := by
    rw [show (P - taylorPolyMap j f x).eval = P.eval - (taylorPolyMap j f x).eval from
      funext fun w ↦ PolyMap.eval_sub P (taylorPolyMap j f x) w]
    exact (AgreeToOrderEuclid.sub_zero_iff (P.contDiff.contDiffAt.of_le (by simp))
      ((taylorPolyMap j f x).contDiff.contDiffAt.of_le (by simp))).mpr
      (hP.trans (taylorPolyMap_agreeToOrder j hf).symm)
  set R : PolyMap d j W := P - taylorPolyMap j f x
  suffices hR : R = 0 from sub_eq_zero.mp hR
  have hR_zero : ∀ α : MultiIndexLe d j, multiIndexPartial α.1 R.eval x = 0 := fun α ↦ by
    have h0_cd : ContDiffAt ℝ j (0 : EuclideanSpace ℝ (Fin d) → W) x := contDiffAt_const
    simpa [multiIndexPartial_zero_fun] using (agreeToOrderEuclid_iff_multiIndexPartial
      (R.contDiff.contDiffAt.of_le (by simp)) h0_cd).mp hdiff α
  let Q : PolyMap d j W := ∑ α : MultiIndexLe d j,
    PolyMap.smulVec (shiftedMonomialPoly d j α (-x)) ((multiFactorial α.1 : ℝ) • R.coeff α)
  have hQ : Q.eval = fun y ↦ R.eval (y + x) := funext fun y ↦ by
    rw [PolyMap.eval_sum, PolyMap.eval_def]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [PolyMap.smulVec_eval, shiftedMonomialPoly_eval, sub_neg_eq_add, smul_smul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1))]
  have hQ0 : Q = 0 := by
    ext α
    have hpart := congrFun (congrArg (multiIndexPartial α.1) hQ) 0
    rw [Q.multiIndexPartial_eval_zero, multiIndexPartial_comp_add α.1 R.contDiff x 0,
      zero_add, hR_zero α] at hpart
    simp only [α.2, ↓reduceDIte] at hpart
    exact (smul_eq_zero.mp hpart).resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1))
  apply PolyMap.eval_injective; funext y
  have hy := congrFun hQ (y - x)
  rw [hQ0, PolyMap.eval_zero, sub_add_cancel] at hy; simpa using hy.symm

@[simp]
theorem taylorPolyMap_polyMap (j : ℕ) (P : PolyMap d j W) (x : EuclideanSpace ℝ (Fin d)) :
    taylorPolyMap j P.eval x = P :=
  (taylorPolyMap_unique j (P.contDiff.contDiffAt.of_le (by simp))
    (AgreeToOrderEuclid.refl j x P.eval)).symm

theorem taylorPolyMap_congr_of_agreeToOrder (j : ℕ) {f g : EuclideanSpace ℝ (Fin d) → W}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x)
    (h : AgreeToOrderEuclid j x f g) :
    taylorPolyMap j f x = taylorPolyMap j g x :=
  taylorPolyMap_unique j hg ((taylorPolyMap_agreeToOrder j hf).trans h)

/-- Smooth dependence of `x ↦ taylorPolyMap j f x` on an open set `U` where `f` is `C^∞`. -/
theorem contDiffOn_taylorPolyMap (j : ℕ) {f : EuclideanSpace ℝ (Fin d) → W}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (taylorPolyMap j f) U :=
  ContDiffOn.sum fun α _ ↦
    (PolyMap.contDiff_smulVec_uncurry (d := d) (j := j) (W := W)).comp_contDiffOn
      ((contDiff_shiftedMonomialPoly d j α).contDiffOn.prodMk
        (contDiffOn_multiIndexPartial hf hU α.1))

end TaylorPolyMap

/-! ### Polynomial composition and induced pushforward `polyPushforward` -/

section PolyCompAndPushforward

variable {d j : ℕ}

namespace PolyMap

/-- Truncated polynomial composition `Ω(P, Q) = Tay_0^j(P ∘ Q)` on
`PolyMap d j (EuclideanSpace ℝ (Fin d))`. -/
@[expose]
noncomputable def polyComp (P Q : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    PolyMap d j (EuclideanSpace ℝ (Fin d)) := taylorPolyMap j (P.eval ∘ Q.eval) 0

theorem polyComp_def (P Q : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    polyComp P Q = taylorPolyMap j (P.eval ∘ Q.eval) 0 := rfl

@[simp] theorem polyComp_zero_left (Q : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    polyComp (0 : PolyMap d j (EuclideanSpace ℝ (Fin d))) Q = 0 := by
  rw [polyComp_def, show (0 : PolyMap d j (EuclideanSpace ℝ (Fin d))).eval ∘ Q.eval = 0 from
    by ext x; simp, taylorPolyMap_zero]
@[simp] theorem polyComp_id_left (hj : 1 ≤ j) (Q : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    polyComp (PolyMap.id d j hj) Q = Q := by
  rw [polyComp_def, eval_id, Function.id_comp, taylorPolyMap_polyMap]
@[simp] theorem polyComp_id_right (hj : 1 ≤ j) (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    polyComp P (PolyMap.id d j hj) = P := by
  rw [polyComp_def, eval_id, Function.comp_id, taylorPolyMap_polyMap]

private theorem contDiff_eval_comp_eval (d j : ℕ) :
    ContDiff ℝ ∞ (fun q : (PolyMap d j (EuclideanSpace ℝ (Fin d)) ×
        PolyMap d j (EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      q.1.1.eval (q.1.2.eval q.2)) := by
  let E := EuclideanSpace ℝ (Fin d); let V := PolyMap d j E
  have hQ : ContDiff ℝ ∞ (fun q : (V × V) × E ↦ q.1.2.eval q.2) :=
    ContDiff.sum fun β _ ↦ ((contDiff_multiMonomial β.1).comp contDiff_snd).smul
      ((coeffCLM (W := E) β).contDiff.comp (contDiff_snd.comp contDiff_fst))
  exact ContDiff.sum fun α _ ↦ ((contDiff_multiMonomial α.1).comp hQ).smul
    ((coeffCLM (W := E) α).contDiff.comp (contDiff_fst.comp contDiff_fst))

/-- Joint smoothness of truncated polynomial composition `(P, Q) ↦ polyComp P Q`. -/
theorem contDiff_polyComp (d j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (polyComp (d := d) (j := j))) := by
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  let e : V ≃L[ℝ] (MultiIndexLe d j → EuclideanSpace ℝ (Fin d)) :=
    (PolyMap.coeffEquiv (d := d) (j := j) (W := EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun p : V × V ↦ e (polyComp p.1 p.2)) := by
    refine contDiff_pi.mpr fun α ↦ ?_
    have hslice : ContDiff ℝ ∞ (fun p : V × V ↦ (multiFactorial α.1 : ℝ)⁻¹ •
        TauCeti.coordinateDeriv (multiIndexWord α.1) (fun x ↦ p.1.eval (p.2.eval x)) 0) :=
      ContDiff.const_smul (multiFactorial α.1 : ℝ)⁻¹
        (TauCeti.contDiff_coordinateDeriv_slice (contDiff_eval_comp_eval d j)
          (multiIndexWord α.1) 0)
    have hcoeff : (fun p : V × V ↦ (e (polyComp p.1 p.2)) α) =
        fun p : V × V ↦ (multiFactorial α.1 : ℝ)⁻¹ •
          TauCeti.coordinateDeriv (multiIndexWord α.1) (fun x ↦ p.1.eval (p.2.eval x)) 0 :=
      funext fun p ↦ by
        change (polyComp p.1 p.2).coeff α = _
        rw [polyComp_def, taylorPolyMap_zero_coeff, multiIndexPartial_def]; rfl
    rwa [hcoeff]
  exact e.comp_contDiff_iff.mp hpi

/-- Associativity of truncated polynomial composition when `R.eval 0 = 0`. -/
theorem polyComp_assoc (P Q R : PolyMap d j (EuclideanSpace ℝ (Fin d))) (hR : R.eval 0 = 0) :
    polyComp (polyComp P Q) R = polyComp P (polyComp Q R) := by
  have hPQ : AgreeToOrderEuclid j 0 (polyComp P Q).eval (P.eval ∘ Q.eval) :=
    taylorPolyMap_agreeToOrder j ((P.contDiff.comp Q.contDiff).contDiffAt.of_le (by simp))
  have h1 : AgreeToOrderEuclid j 0 ((polyComp P Q).eval ∘ R.eval) ((P.eval ∘ Q.eval) ∘ R.eval) :=
    AgreeToOrderEuclid.comp_right (R.contDiff.contDiffAt.of_le (by simp))
      ((polyComp P Q).contDiff.contDiffAt.of_le (by simp))
      ((P.contDiff.comp Q.contDiff).contDiffAt.of_le (by simp)) (hR.symm ▸ hPQ)
  have hQR : AgreeToOrderEuclid j 0 (Q.eval ∘ R.eval) (polyComp Q R).eval :=
    (taylorPolyMap_agreeToOrder j ((Q.contDiff.comp R.contDiff).contDiffAt.of_le (by simp))).symm
  have h2 : AgreeToOrderEuclid j 0 (P.eval ∘ (Q.eval ∘ R.eval)) (P.eval ∘ (polyComp Q R).eval) :=
    AgreeToOrderEuclid.comp_left ((Q.contDiff.comp R.contDiff).contDiffAt.of_le (by simp))
      ((polyComp Q R).contDiff.contDiffAt.of_le (by simp))
      (P.contDiff.contDiffAt.of_le (by simp)) hQR
  exact taylorPolyMap_congr_of_agreeToOrder j
    (((polyComp P Q).contDiff.comp R.contDiff).contDiffAt.of_le (by simp))
    ((P.contDiff.comp (polyComp Q R).contDiff).contDiffAt.of_le (by simp)) (h1.trans h2)

end PolyMap

end PolyCompAndPushforward

end Papers.arxiv_1608_06595
