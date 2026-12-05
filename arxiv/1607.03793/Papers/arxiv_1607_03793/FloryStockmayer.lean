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

public import Papers.arxiv_1607_03793.TransitionCriteria

/-!
# Flory-Stockmayer Step-Polymerization Gelation Specialization

Complete formalization under standard Lean axioms of Section III.C (*Relation to Flory-Stockmayer
gelation theory*, `GWC.tex`, lines 545-599) of Ivan Kryven, *Emergence of the giant weak-component
in directed random graphs with arbitrary degree distributions* (`arXiv:1607.03793v1`, Physical
Review E 94, 012315, 2016), together with verified counterexamples and repairs for the printed
monomer-point and second-moment typos.

## Main results

- `Papers.arxiv_1607_03793.floryStockmayerPMF_support_finite`,
  `hasSecondMoments_floryStockmayerPMF`, `moment_floryStockmayerPMF_one_zero`,
  `moment_floryStockmayerPMF_zero_one`, `moment_floryStockmayerPMF_two_zero`,
  `moment_floryStockmayerPMF_zero_two`, `moment_floryStockmayerPMF_one_one`: finite support,
  finiteness of second moments, and exact closed-form initial moments (`eq:momFlory`).
- `Papers.arxiv_1607_03793.printedFloryPMF`, `erratum_printedFlorySpec_counterexample`,
  `erratum_florySecondMoment_typo_counterexample`: genuine-`PMF` counterexamples showing that the
  printed points `(1, 0), (0, 1), (n, 0)` violate `eq:momFlory` and `4 f₁ + n^2 f₃` repairs the
  printed `f^2` typo.
- `Papers.arxiv_1607_03793.finiteTimeParamA1_floryStockmayer`,
  `finiteTimeParamA2_floryStockmayer`, `finiteTimeGelationCondition_floryStockmayer_iff`,
  `finiteTimeGelation_evolving_floryStockmayer_iff`: explicit finite-time gelation polynomials and
  equivalence with finite-time giant weak-component emergence.
- `Papers.arxiv_1607_03793.criticalInFraction_floryStockmayer`,
  `criticalInFraction_floryStockmayer_eq_alpha`, `criticalOutFraction_floryStockmayer_eq_alpha`,
  `flory_gelation_iff_chain`, `evolving_floryStockmayer_gelation_iff`,
  `floryStockmayer_n3_evolving_witness`: critical conversion fractions (`eq:cxcrit`, `eq:flo`),
  exact evolving-process gelation equivalence with `α > α_c` (`eq:last`), and concrete `n = 3`
  subcritical/supercritical witnesses.

## Source correspondence

- `GWC.tex` lines 552-561 (`eq:momFlory`): three-species monomer mixture and raw moments.
- `GWC.tex` lines 562-580 (`eq:cxcrit`): finite-time gelation conditions and critical conversion
  threshold `c_{n,critical}`.
- `GWC.tex` lines 581-599 (`eq:flo`, `eq:last`): classical Flory-Stockmayer parameters `α_c`,
  `ρ`, `r`, `p_A`, `p_B`, and `α > α_c`.
-/

public section

namespace Papers.arxiv_1607_03793

open scoped ENNReal NNReal

/-! ### Finite Support, Moments (`eq:momFlory`), and Evolving Process Specialization -/

private lemma threePointSum_tsum {P : PMF (ℕ × ℕ)} {p₁ p₂ p₃ : ℕ × ℕ} {w₁ w₂ w₃ : ℝ}
    (hsupp : ∀ a b : ℕ, probMass P a b =
      (if (a, b) = p₁ then w₁ else 0) +
      (if (a, b) = p₂ then w₂ else 0) +
      (if (a, b) = p₃ then w₃ else 0))
    (g : ℕ × ℕ → ℝ) :
    (∑' p : ℕ × ℕ, g p * (P p).toReal) = g p₁ * w₁ + g p₂ * w₂ + g p₃ * w₃ := by
  let S : Finset (ℕ × ℕ) := {p₁, p₂, p₃}
  have hzero : ∀ p : ℕ × ℕ, p ∉ S → g p * (P p).toReal = 0 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hpm : (P p).toReal = 0 := by
      rw [← probMass_apply, hsupp p.1 p.2]
      simp [hp.1, hp.2.1, hp.2.2]
    rw [hpm, mul_zero]
  have hsingle : ∀ (q : ℕ × ℕ) (c : ℝ), q ∈ S →
      (∑ p ∈ S, g p * (if p = q then c else 0)) = g q * c := by
    intro q c hq
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hq'
      exact False.elim (hq' hq)
  rw [tsum_eq_sum hzero]
  calc
    (∑ p ∈ S, g p * (P p).toReal)
        = ∑ p ∈ S,
            (g p * (if p = p₁ then w₁ else 0) +
             g p * (if p = p₂ then w₂ else 0) +
             g p * (if p = p₃ then w₃ else 0)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← probMass_apply, hsupp p.1 p.2]
          ring
    _ = (∑ p ∈ S, g p * (if p = p₁ then w₁ else 0)) +
        (∑ p ∈ S, g p * (if p = p₂ then w₂ else 0)) +
        (∑ p ∈ S, g p * (if p = p₃ then w₃ else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = g p₁ * w₁ + g p₂ * w₂ + g p₃ * w₃ := by
          rw [hsingle p₁ w₁ (by simp [S]),
            hsingle p₂ w₂ (by simp [S]),
            hsingle p₃ w₃ (by simp [S])]

private lemma threePointSupport_finite {P : PMF (ℕ × ℕ)} {p₁ p₂ p₃ : ℕ × ℕ} {w₁ w₂ w₃ : ℝ}
    (hsupp : ∀ a b : ℕ, probMass P a b =
      (if (a, b) = p₁ then w₁ else 0) +
      (if (a, b) = p₂ then w₂ else 0) +
      (if (a, b) = p₃ then w₃ else 0)) :
    P.support.Finite := by
  refine ({p₁, p₂, p₃} : Set (ℕ × ℕ)).toFinite.subset fun p hp ↦ ?_
  rw [PMF.mem_support_iff] at hp
  by_contra hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  have hzero : (P p).toReal = 0 := by
    rw [← probMass_apply, hsupp p.1 p.2]
    simp [hmem.1, hmem.2.1, hmem.2.2]
  exact hp ((ENNReal.toReal_eq_zero_iff (P p)).mp hzero |>.resolve_right (P.apply_ne_top p))

/-- `floryStockmayerPMF` is finitely supported on `{(2, 0), (0, 2), (n, 0)}`. -/
theorem floryStockmayerPMF_support_finite {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n).support.Finite :=
  threePointSupport_finite (probMass_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n)

/-- Every partial moment of `floryStockmayerPMF` is summable. -/
theorem hasMoment_floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n i j : ℕ) :
    HasMoment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) i j :=
  hasMoment_of_finite_support (floryStockmayerPMF_support_finite hf₁ hf₂ hf₃ hsum n) i j

/-- `floryStockmayerPMF` has finite second moments for all species fractions and `n`. -/
theorem hasSecondMoments_floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    HasSecondMoments (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) :=
  hasSecondMoments_of_finite_support (floryStockmayerPMF_support_finite hf₁ hf₂ hf₃ hsum n)

/-- General `(i, j)`-th partial moment of `floryStockmayerPMF`. -/
theorem moment_floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n i j : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) i j =
      (2 : ℝ) ^ i * (0 : ℝ) ^ j * f₁ +
        (0 : ℝ) ^ i * (2 : ℝ) ^ j * f₂ +
        (n : ℝ) ^ i * (0 : ℝ) ^ j * f₃ := by
  rw [moment_apply]
  simpa using threePointSum_tsum (probMass_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n)
    (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ i * (p.2 : ℝ) ^ j)

/-- First in-moment `ν_{1,0} = 2 f₁ + n f₃` (`eq:momFlory`). -/
theorem moment_floryStockmayerPMF_one_zero {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 1 0 = 2 * f₁ + (n : ℝ) * f₃ := by
  rw [moment_floryStockmayerPMF]
  simp

/-- First out-moment `ν_{0,1} = 2 f₂` (`eq:momFlory`). -/
theorem moment_floryStockmayerPMF_zero_one {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 0 1 = 2 * f₂ := by
  rw [moment_floryStockmayerPMF]
  simp

/-- Second pure in-moment `ν_{2,0} = 4 f₁ + n^2 f₃` (`eq:momFlory`, repairing `f^2`). -/
theorem moment_floryStockmayerPMF_two_zero {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 2 0 = 4 * f₁ + (n : ℝ) ^ 2 * f₃ := by
  rw [moment_floryStockmayerPMF]
  norm_num

/-- Second pure out-moment `ν_{0,2} = 4 f₂` (`eq:momFlory`). -/
theorem moment_floryStockmayerPMF_zero_two {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 0 2 = 4 * f₂ := by
  rw [moment_floryStockmayerPMF]
  norm_num

/-- Mixed second moment `ν_{1,1} = 0` (`eq:momFlory`). -/
theorem moment_floryStockmayerPMF_one_one {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    moment (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) 1 1 = 0 := by
  rw [moment_floryStockmayerPMF]
  simp

/-- Mean initial in-degree `meanDegree (floryStockmayerPMF ...) = 2 f₁ + n f₃`. -/
theorem meanDegree_floryStockmayerPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    meanDegree (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) = 2 * f₁ + (n : ℝ) * f₃ := by
  rw [meanDegree_def, moment_floryStockmayerPMF_one_zero]

/-- Initial stoichiometric balance `IsEdgeBalanced` holds iff `2 f₁ + n f₃ = 2 f₂`. -/
theorem isEdgeBalanced_floryStockmayerPMF_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    IsEdgeBalanced (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) ↔
      2 * f₁ + (n : ℝ) * f₃ = 2 * f₂ := by
  rw [isEdgeBalanced_iff, moment_floryStockmayerPMF_one_zero, moment_floryStockmayerPMF_zero_one]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨hasMoment_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n 1 0,
     hasMoment_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n 0 1, h⟩⟩

/-- Evolving degree distribution of the Flory-Stockmayer mixture has finite second moments and
vanishing mixed moment `μ_{1,1}(t) = 0` at every `t ≥ 0`. -/
theorem evolvingDegreePMF_floryStockmayer_second_moments {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ)
    (hA : 0 < 2 * f₁ + (n : ℝ) * f₃) (hf₂_pos : 0 < f₂) {t : ℝ} (ht : 0 ≤ t) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    have h₁₀ : 0 < moment P 1 0 := by rw [moment_floryStockmayerPMF_one_zero]; exact hA
    have h₀₁ : 0 < moment P 0 1 := by rw [moment_floryStockmayerPMF_zero_one]; positivity
    HasSecondMoments (evolvingDegreePMF P h₁₀ h₀₁ ht) ∧
      moment (evolvingDegreePMF P h₁₀ h₀₁ ht) 1 1 = 0 := by
  intro P h₁₀ h₀₁
  have hP := hasSecondMoments_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
  refine ⟨hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht, ?_⟩
  rw [moment_evolvingDegreePMF_one_one hP h₁₀ h₀₁ ht,
    moment_floryStockmayerPMF_one_one, mul_zero]

/-! ### Erratum III.C.1: Printed Species Points `(1, 0), (0, 1), (n, 0)` and `f^2` Typo -/

private def printedFloryPoint (n : ℕ) : Fin 3 → ℕ × ℕ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨_ + 2, _⟩ => (n, 0)

private noncomputable def printedFloryWeight (f₁ f₂ f₃ : ℝ) : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal f₁
  | ⟨1, _⟩ => ENNReal.ofReal f₂
  | ⟨_ + 2, _⟩ => ENNReal.ofReal f₃

private theorem sum_printedFloryWeight {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) :
    (∑ i : Fin 3, printedFloryWeight f₁ f₂ f₃ i) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [printedFloryWeight]
  rw [← ENNReal.ofReal_add hf₁ hf₂, ← ENNReal.ofReal_add (add_nonneg hf₁ hf₂) hf₃,
    hsum, ENNReal.ofReal_one]

/-- Literal printed degree-bound distribution `(1, 0) ↦ f₁`, `(0, 1) ↦ f₂`, `(n, 0) ↦ f₃`
used to verify Erratum III.C.1 against `eq:momFlory`. -/
noncomputable def printedFloryPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1)
    (n : ℕ) : PMF (ℕ × ℕ) :=
  (PMF.ofFintype (printedFloryWeight f₁ f₂ f₃)
    (sum_printedFloryWeight hf₁ hf₂ hf₃ hsum)).map (printedFloryPoint n)

/-- Point mass of `printedFloryPMF` at any `(a, b) : ℕ × ℕ`. -/
theorem probMass_printedFloryPMF {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1)
    (n a b : ℕ) :
    probMass (printedFloryPMF hf₁ hf₂ hf₃ hsum n) a b =
      (if (a, b) = (1, 0) then f₁ else 0) +
      (if (a, b) = (0, 1) then f₂ else 0) +
      (if (a, b) = (n, 0) then f₃ else 0) := by
  simp only [probMass_apply, printedFloryPMF, PMF.map_apply, tsum_fintype,
    Fin.sum_univ_three, PMF.ofFintype_apply]
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨by dsimp [printedFloryWeight]; split_ifs <;> simp,
        by dsimp [printedFloryWeight]; split_ifs <;> simp⟩)
      (by dsimp [printedFloryWeight]; split_ifs <;> simp),
    ENNReal.toReal_add
      (by dsimp [printedFloryWeight]; split_ifs <;> simp)
      (by dsimp [printedFloryWeight]; split_ifs <;> simp)]
  congr 1
  · congr 1
    · dsimp [printedFloryPoint, printedFloryWeight]
      by_cases h : (a, b) = (1, 0) <;> simp [h, ENNReal.toReal_ofReal hf₁]
    · dsimp [printedFloryPoint, printedFloryWeight]
      by_cases h : (a, b) = (0, 1) <;> simp [h, ENNReal.toReal_ofReal hf₂]
  · dsimp [printedFloryPoint, printedFloryWeight]
    by_cases h : (a, b) = (n, 0) <;> simp [h, ENNReal.toReal_ofReal hf₃]

/-- Counterexample to the printed point specification `P(1, 0) = f₁, P(0, 1) = f₂, P(n, 0) = f₃`:
at `f₁ = 1 / 2, f₂ = 1 / 2, f₃ = 0`, `printedFloryPMF` violates `eq:momFlory`, whereas
`floryStockmayerPMF` (`(2, 0), (0, 2), (n, 0)`) satisfies `eq:momFlory`. -/
theorem erratum_printedFlorySpec_counterexample (n : ℕ) :
    let hf₁ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hf₂ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hf₃ : (0 : ℝ) ≤ 0 := le_rfl
    let hsum : (1 / 2 : ℝ) + 1 / 2 + 0 = 1 := by norm_num
    let P_printed := printedFloryPMF hf₁ hf₂ hf₃ hsum n
    let P_repaired := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    moment P_printed 1 0 = 1 / 2 ∧ moment P_printed 1 0 ≠ 2 * (1 / 2) + (n : ℝ) * 0 ∧
      moment P_printed 0 1 = 1 / 2 ∧ moment P_printed 0 1 ≠ 2 * (1 / 2) ∧
      moment P_repaired 1 0 = 2 * (1 / 2) + (n : ℝ) * 0 ∧
      moment P_repaired 0 1 = 2 * (1 / 2) := by
  intro hf₁ hf₂ hf₃ hsum P_printed P_repaired
  have hm₁₀ : moment P_printed 1 0 = 1 / 2 := by
    rw [moment_apply, threePointSum_tsum (probMass_printedFloryPMF hf₁ hf₂ hf₃ hsum n)]
    norm_num
  have hm₀₁ : moment P_printed 0 1 = 1 / 2 := by
    rw [moment_apply, threePointSum_tsum (probMass_printedFloryPMF hf₁ hf₂ hf₃ hsum n)]
    norm_num
  refine ⟨hm₁₀, ?_, hm₀₁, ?_,
    moment_floryStockmayerPMF_one_zero hf₁ hf₂ hf₃ hsum n,
    moment_floryStockmayerPMF_zero_one hf₁ hf₂ hf₃ hsum n⟩
  · rw [hm₁₀]; norm_num
  · rw [hm₀₁]; norm_num

/-- Counterexample to the printed `f^2` typo in `ν_{2,0} = 4 f₁ + f^2 f₃` (`eq:momFlory`):
at `n = 3, f₁ = 1 / 4, f₂ = 1 / 2, f₃ = 1 / 4`, `moment P 2 0 = 4 f₁ + 3^2 f₃ = 13 / 4`, which
differs from `4 f₁ + f^2 f₃` for every `f ∈ [0, 1]`. -/
theorem erratum_florySecondMoment_typo_counterexample :
    let hf₁ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hf₂ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hf₃ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hsum : (1 / 4 : ℝ) + 1 / 2 + 1 / 4 = 1 := by norm_num
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum 3
    moment P 2 0 = 4 * (1 / 4) + (3 : ℝ) ^ 2 * (1 / 4) ∧
      ∀ f : ℝ, 0 ≤ f → f ≤ 1 → moment P 2 0 ≠ 4 * (1 / 4) + f ^ 2 * (1 / 4) := by
  intro hf₁ hf₂ hf₃ hsum P
  have hm : moment P 2 0 = 4 * (1 / 4) + (3 : ℝ) ^ 2 * (1 / 4) :=
    moment_floryStockmayerPMF_two_zero hf₁ hf₂ hf₃ hsum 3
  refine ⟨hm, fun f hf₀ hf₁' hcontra ↦ ?_⟩
  have hsq : f ^ 2 ≤ 1 := by nlinarith
  linarith

/-! ### Finite-Time Gelation Criteria (`GWC.tex` lines 562-572) -/

/-- Explicit polynomial formula for `finiteTimeParamA1` on `floryStockmayerPMF`:
`A_1 = 2 f₂ (2 f₁ - 2 f₂ + (n^2 - n) f₃)`. -/
theorem finiteTimeParamA1_floryStockmayer {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    finiteTimeParamA1 (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      2 * (f₂ * (2 * f₁ - 2 * f₂ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃)) := by
  rw [finiteTimeParamA1_def, moment_floryStockmayerPMF_zero_two,
    moment_floryStockmayerPMF_zero_one, moment_floryStockmayerPMF_two_zero,
    moment_floryStockmayerPMF_one_zero, moment_floryStockmayerPMF_one_one]
  ring

/-- Explicit polynomial formula for `finiteTimeParamA2` on `floryStockmayerPMF`:
`A_2 = 2 f₂ (2 f₁ + (n^2 - n) f₃) - (2 f₁ + n f₃)^2`. -/
theorem finiteTimeParamA2_floryStockmayer {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    finiteTimeParamA2 (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) - (2 * f₁ + (n : ℝ) * f₃) ^ 2 := by
  rw [finiteTimeParamA2_def, moment_floryStockmayerPMF_zero_two,
    moment_floryStockmayerPMF_zero_one, moment_floryStockmayerPMF_two_zero,
    moment_floryStockmayerPMF_one_zero, moment_floryStockmayerPMF_one_one]
  ring

/-- Positivity equivalence for `finiteTimeParamA1` matching part (a) of `GWC.tex` line 566. -/
theorem finiteTimeParamA1_floryStockmayer_pos_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    0 < finiteTimeParamA1 (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) ↔
      0 < f₂ * (2 * f₁ - 2 * f₂ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) := by
  rw [finiteTimeParamA1_floryStockmayer]
  constructor <;> intro h <;> linarith

/-- Positivity equivalence for `finiteTimeParamA2` matching part (b) of `GWC.tex` line 569. -/
theorem finiteTimeParamA2_floryStockmayer_pos_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    0 < finiteTimeParamA2 (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) ↔
      0 < 2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) - (2 * f₁ + (n : ℝ) * f₃) ^ 2 := by
  rw [finiteTimeParamA2_floryStockmayer]

/-- Equivalence between the general finite-time phase-transition condition `(A₁ > 0 ∧ ν₀₁ ≥ ν₁₀) ∨
(A₂ > 0 ∧ ν₀₁ ≤ ν₁₀)` and the printed Flory-Stockmayer gelation inequalities (a)-(b). -/
theorem finiteTimeGelationCondition_floryStockmayer_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    ((0 < finiteTimeParamA1 P ∧ moment P 0 1 ≥ moment P 1 0) ∨
      (0 < finiteTimeParamA2 P ∧ moment P 0 1 ≤ moment P 1 0)) ↔
      (0 < f₂ * (2 * f₁ - 2 * f₂ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) ∧
        2 * f₂ ≥ 2 * f₁ + (n : ℝ) * f₃) ∨
      (0 < 2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) - (2 * f₁ + (n : ℝ) * f₃) ^ 2 ∧
        2 * f₂ ≤ 2 * f₁ + (n : ℝ) * f₃) := by
  intro P
  rw [finiteTimeParamA1_floryStockmayer_pos_iff, finiteTimeParamA2_floryStockmayer_pos_iff,
    moment_floryStockmayerPMF_zero_one, moment_floryStockmayerPMF_one_zero]

/-! ### Critical Conversion Fractions and Flory-Stockmayer Threshold Equivalences -/

private lemma flory_denom_pos_of_ge_two {f₁ f₃ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf₃ : 0 ≤ f₃) (hA : 0 < 2 * f₁ + (n : ℝ) * f₃) :
    0 < f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquad : (n : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
  have hmul : (n : ℝ) * f₃ ≤ ((n : ℝ) ^ 2 - (n : ℝ)) * f₃ :=
    mul_le_mul_of_nonneg_right hquad hf₃
  linarith

/-- Closed-form critical in-spot conversion fraction `c_{n,critical}` (`eq:cxcrit`). -/
theorem criticalInFraction_floryStockmayer {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ)
    (hf₂_pos : 0 < f₂) (hD_pos : 0 < f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃) :
    criticalInFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      Real.sqrt (f₂ / (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃)) := by
  set D := f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃
  have hrad : (4 * f₂ - 2 * f₂) * (4 * f₁ + (n : ℝ) ^ 2 * f₃ - (2 * f₁ + (n : ℝ) * f₃)) =
      (2 * Real.sqrt f₂ * Real.sqrt D) ^ 2 := by
    have h1 : Real.sqrt f₂ ^ 2 = f₂ := Real.sq_sqrt hf₂
    have h2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    calc
      (4 * f₂ - 2 * f₂) * (4 * f₁ + (n : ℝ) ^ 2 * f₃ - (2 * f₁ + (n : ℝ) * f₃))
          = 4 * f₂ * D := by dsimp [D]; ring
      _ = 4 * (Real.sqrt f₂ ^ 2) * (Real.sqrt D ^ 2) := by rw [h1, h2]
      _ = (2 * Real.sqrt f₂ * Real.sqrt D) ^ 2 := by ring
  rw [criticalInFraction_def, moment_floryStockmayerPMF_zero_one,
    moment_floryStockmayerPMF_one_one, moment_floryStockmayerPMF_zero_two,
    moment_floryStockmayerPMF_two_zero, moment_floryStockmayerPMF_one_zero, hrad,
    Real.sqrt_sq (by positivity), zero_add, Real.sqrt_div hf₂]
  have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hsq : Real.sqrt f₂ * Real.sqrt f₂ = f₂ := Real.mul_self_sqrt hf₂
  rw [div_eq_div_iff (by positivity) hsD]
  calc
    2 * f₂ * Real.sqrt D
        = 2 * (Real.sqrt f₂ * Real.sqrt f₂) * Real.sqrt D := by rw [hsq]
    _ = Real.sqrt f₂ * (2 * Real.sqrt f₂ * Real.sqrt D) := by ring

/-- Closed-form critical out-spot conversion fraction `c_{k,critical} = r c_{n,critical}`. -/
theorem criticalOutFraction_floryStockmayer {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ)
    (hf₂_pos : 0 < f₂) (hD_pos : 0 < f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃) :
    criticalOutFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      floryStoichRatio f₁ f₂ f₃ n *
        Real.sqrt (f₂ / (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃)) := by
  have hrel : criticalOutFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      floryStoichRatio f₁ f₂ f₃ n *
        criticalInFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) := by
    rw [criticalOutFraction_def, criticalInFraction_def, floryStoichRatio_def,
      moment_floryStockmayerPMF_one_zero, moment_floryStockmayerPMF_zero_one]
    have hf₂_ne : f₂ ≠ 0 := hf₂_pos.ne'
    field_simp
  rw [hrel, criticalInFraction_floryStockmayer hf₁ hf₂ hf₃ hsum n hf₂_pos hD_pos]

/-- Exact Flory branching denominator identity
`α_c + ρ - α_c ρ = 2 (f₁ + (n^2 - n) f₃ / 2) / ((n - 1)(2 f₁ + n f₃))`. -/
theorem floryAlphaCrit_add_rho_sub_mul (f₁ f₃ : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (hA_ne : 2 * f₁ + (n : ℝ) * f₃ ≠ 0) :
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    αc + ρ - αc * ρ =
      2 * (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃) /
        (((n : ℝ) - 1) * (2 * f₁ + (n : ℝ) * f₃)) := by
  have hn_sub : (n : ℝ) - 1 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [floryAlphaCrit_def, floryRho_def]
  field_simp
  ring

/-- Positivity of `α_c + ρ - α_c ρ` for `n ≥ 2` and `2 f₁ + n f₃ > 0`. -/
private lemma floryAlphaCrit_add_rho_sub_mul_pos {f₁ f₃ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf₃ : 0 ≤ f₃) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃) :
    0 < floryAlphaCrit n + floryRho f₁ f₃ n - floryAlphaCrit n * floryRho f₁ f₃ n := by
  rw [floryAlphaCrit_add_rho_sub_mul f₁ f₃ hn hA_pos.ne']
  have hn_pos : 0 < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hD_pos := flory_denom_pos_of_ge_two hn hf₃ hA_pos
  positivity

/-- Identity `α_c / (r (α_c + ρ - α_c ρ)) = f₂ / (f₁ + (n^2 - n) f₃ / 2)`. -/
theorem floryAlphaCrit_div_stoich_mul (f₁ f₂ f₃ : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_ne : f₂ ≠ 0) (hA_ne : 2 * f₁ + (n : ℝ) * f₃ ≠ 0) :
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    let r := floryStoichRatio f₁ f₂ f₃ n
    αc / (r * (αc + ρ - αc * ρ)) = f₂ / (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃) := by
  have hn_sub : (n : ℝ) - 1 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  dsimp only
  rw [floryAlphaCrit_add_rho_sub_mul f₁ f₃ hn hA_ne, floryAlphaCrit_def, floryStoichRatio_def]
  field_simp

/-- Critical in-spot conversion fraction expressed in Flory's `(α_c, ρ, r)` variables
(`eq:flo`). -/
theorem criticalInFraction_floryStockmayer_eq_alpha {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_pos : 0 < f₂) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃) :
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    let r := floryStoichRatio f₁ f₂ f₃ n
    criticalInFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      Real.sqrt (αc / (r * (αc + ρ - αc * ρ))) := by
  intro αc ρ r
  dsimp only [αc, ρ, r]
  have hD_pos := flory_denom_pos_of_ge_two hn hf₃ hA_pos
  rw [criticalInFraction_floryStockmayer hf₁ hf₂ hf₃ hsum n hf₂_pos hD_pos,
    floryAlphaCrit_div_stoich_mul f₁ f₂ f₃ hn hf₂_pos.ne' hA_pos.ne']

/-- Critical out-spot conversion fraction expressed in Flory's `(α_c, ρ, r)` variables
(`eq:flo`). -/
theorem criticalOutFraction_floryStockmayer_eq_alpha {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_pos : 0 < f₂) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃) :
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    let r := floryStoichRatio f₁ f₂ f₃ n
    criticalOutFraction (floryStockmayerPMF hf₁ hf₂ hf₃ hsum n) =
      Real.sqrt (r * αc / (αc + ρ - αc * ρ)) := by
  intro αc ρ r
  dsimp only [αc, ρ, r]
  have hD_pos := flory_denom_pos_of_ge_two hn hf₃ hA_pos
  have hr_pos : 0 < floryStoichRatio f₁ f₂ f₃ n := by
    rw [floryStoichRatio_def]
    positivity
  have hiden : floryStoichRatio f₁ f₂ f₃ n * floryAlphaCrit n /
      (floryAlphaCrit n + floryRho f₁ f₃ n - floryAlphaCrit n * floryRho f₁ f₃ n) =
      floryStoichRatio f₁ f₂ f₃ n ^ 2 *
        (f₂ / (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃)) := by
    rw [← floryAlphaCrit_div_stoich_mul f₁ f₂ f₃ hn hf₂_pos.ne' hA_pos.ne']
    have hr_ne : floryStoichRatio f₁ f₂ f₃ n ≠ 0 := hr_pos.ne'
    have hden_ne : floryAlphaCrit n + floryRho f₁ f₃ n -
        floryAlphaCrit n * floryRho f₁ f₃ n ≠ 0 :=
      (floryAlphaCrit_add_rho_sub_mul_pos hn hf₃ hA_pos).ne'
    field_simp
  rw [criticalOutFraction_floryStockmayer hf₁ hf₂ hf₃ hsum n hf₂_pos hD_pos, hiden,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]

/-- Equivalence between the in-spot threshold `c_{n,critical} < p_A` and the out-spot threshold
`c_{k,critical} < r p_A` (`eq:flo`). -/
theorem criticalInFraction_lt_iff_criticalOutFraction_lt {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_pos : 0 < f₂) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃) (pA : ℝ) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    let r := floryStoichRatio f₁ f₂ f₃ n
    criticalInFraction P < pA ↔ criticalOutFraction P < r * pA := by
  intro P r
  have hD_pos := flory_denom_pos_of_ge_two hn hf₃ hA_pos
  have hr_pos : 0 < r := by dsimp [r]; rw [floryStoichRatio_def]; positivity
  rw [criticalOutFraction_floryStockmayer hf₁ hf₂ hf₃ hsum n hf₂_pos hD_pos,
    ← criticalInFraction_floryStockmayer hf₁ hf₂ hf₃ hsum n hf₂_pos hD_pos]
  exact (mul_lt_mul_iff_right₀ hr_pos).symm

/-- Equality `p_B^2 / r * (α_c + ρ - α_c ρ) = floryBranchingCoeff p_A r α_c ρ` when
`p_B = r p_A` (`GWC.tex` line 593). -/
theorem floryBranchingCoeff_eq_of_out (pA r αc ρ : ℝ) (hr : r ≠ 0) :
    (r * pA) ^ 2 / r * (αc + ρ - αc * ρ) = floryBranchingCoeff pA r αc ρ := by
  rw [floryBranchingCoeff_def]
  field_simp

/-- Full chain of gelation equivalences linking `eq:cxcrit`, `eq:flo`, and Flory-Stockmayer's
branching criterion `α > α_c` (`eq:last`). -/
theorem flory_gelation_iff_chain {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_pos : 0 < f₂) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃)
    {pA : ℝ} (hpA : 0 ≤ pA) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    let r := floryStoichRatio f₁ f₂ f₃ n
    let pB := r * pA
    (criticalInFraction P < pA ↔ Real.sqrt (αc / (r * (αc + ρ - αc * ρ))) < pA) ∧
      (criticalOutFraction P < pB ↔ Real.sqrt (r * αc / (αc + ρ - αc * ρ)) < pB) ∧
      (criticalInFraction P < pA ↔ αc < floryBranchingCoeff pA r αc ρ) := by
  intro P αc ρ r pB
  have h1 := criticalInFraction_floryStockmayer_eq_alpha hf₁ hf₂ hf₃ hsum hn hf₂_pos hA_pos
  have h2 := criticalOutFraction_floryStockmayer_eq_alpha hf₁ hf₂ hf₃ hsum hn hf₂_pos hA_pos
  refine ⟨by rw [h1], by rw [h2], ?_⟩
  rw [h1, floryBranchingCoeff_def]
  have hαc_pos : 0 < αc := by
    dsimp [αc]
    rw [floryAlphaCrit_def]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos one_pos (by linarith)
  have hr_pos : 0 < r := by dsimp [r]; rw [floryStoichRatio_def]; positivity
  have hmix_pos : 0 < αc + ρ - αc * ρ := floryAlphaCrit_add_rho_sub_mul_pos hn hf₃ hA_pos
  have hK_pos : 0 < r * (αc + ρ - αc * ρ) := mul_pos hr_pos hmix_pos
  rcases eq_or_lt_of_le hpA with rfl | hpA_pos
  · constructor
    · intro hlt
      exact False.elim ((not_lt_of_ge (Real.sqrt_nonneg _)) hlt)
    · intro hlt
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hlt
      exact False.elim (lt_asymm hαc_pos hlt)
  · rw [Real.sqrt_lt' hpA_pos, div_lt_iff₀ hK_pos, mul_assoc]

/-- Non-vacuous concrete instantiation of the Flory-Stockmayer mixture (`n = 3`,
`f₁ = 1 / 4`, `f₂ = 1 / 2`, `f₃ = 1 / 4`), verifying `2 f₂ ≤ 2 f₁ + n f₃`, `0 < A₂`,
`c_{n,critical} = √(1 / 2)`, and `α_c = 1 / 2`. -/
theorem floryStockmayer_n3_example :
    let hf₁ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hf₂ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hf₃ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hsum : (1 / 4 : ℝ) + 1 / 2 + 1 / 4 = 1 := by norm_num
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum 3
    0 < finiteTimeParamA2 P ∧
      moment P 0 1 ≤ moment P 1 0 ∧
      criticalInFraction P = Real.sqrt (1 / 2) ∧
      floryAlphaCrit 3 = 1 / 2 := by
  intro hf₁ hf₂ hf₃ hsum P
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finiteTimeParamA2_floryStockmayer]; norm_num
  · rw [moment_floryStockmayerPMF_zero_one, moment_floryStockmayerPMF_one_zero]; norm_num
  · rw [criticalInFraction_floryStockmayer hf₁ hf₂ hf₃ hsum 3 (by norm_num) (by norm_num)]
    norm_num
  · rw [floryAlphaCrit_def]; norm_num

/-- Finite-time gelation criterion for the evolving Flory-Stockmayer mixture (`GWC.tex:562-572`):
since `ν_{1,1} = 0 ≤ max ν_{0,1} ν_{1,0}`, a finite-time giant weak component emerges iff one of
the printed Flory-Stockmayer inequalities (a)-(b) holds. -/
theorem finiteTimeGelation_evolving_floryStockmayer_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) (n : ℕ)
    (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃) (hf₂_pos : 0 < f₂) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    have h₁₀ : 0 < moment P 1 0 := by rw [moment_floryStockmayerPMF_one_zero]; exact hA_pos
    have h₀₁ : 0 < moment P 0 1 := by rw [moment_floryStockmayerPMF_zero_one]; positivity
    (∃ t : ℝ, ∃ ht : 0 < t,
        0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) ↔
      (0 < f₂ * (2 * f₁ - 2 * f₂ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) ∧
        2 * f₂ ≥ 2 * f₁ + (n : ℝ) * f₃) ∨
      (0 < 2 * f₂ * (2 * f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) * f₃) - (2 * f₁ + (n : ℝ) * f₃) ^ 2 ∧
        2 * f₂ ≤ 2 * f₁ + (n : ℝ) * f₃) := by
  intro P h₁₀ h₀₁
  have hP := hasSecondMoments_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
  have h11 : moment P 1 1 ≤ max (moment P 0 1) (moment P 1 0) := by
    rw [moment_floryStockmayerPMF_one_one]
    exact le_max_of_le_left h₀₁.le
  rw [← (finiteTimeTransition_iff hP h₁₀ h₀₁).1,
    finiteTimeTransition_iff_of_le_max hP h₁₀ h₀₁ h11]
  exact finiteTimeGelationCondition_floryStockmayer_iff hf₁ hf₂ hf₃ hsum n

/-- Exact evolving-process gelation equivalence (`GWC.tex:574-599`, `eq:cxcrit`, `eq:flo`,
`eq:last`): for `n ≥ 2`, `0 < f₂`, `0 < 2 f₁ + n f₃`, and `t > 0`, writing `p_A = c_n(t)`,
`p_B = c_k(t) = r p_A`, and `α = floryBranchingCoeff p_A r α_c ρ`, the evolving giant weak
component vanishes when `α < α_c`, is strictly positive when `α_c < α`, and satisfies
`1 < branchingSpectralRadius ↔ α_c < α` along with `p_B = r p_A`. -/
theorem evolving_floryStockmayer_gelation_iff {f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hsum : f₁ + f₂ + f₃ = 1) {n : ℕ}
    (hn : 2 ≤ n) (hf₂_pos : 0 < f₂) (hA_pos : 0 < 2 * f₁ + (n : ℝ) * f₃)
    {t : ℝ} (ht : 0 < t) :
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
    have h₁₀ : 0 < moment P 1 0 := by rw [moment_floryStockmayerPMF_one_zero]; exact hA_pos
    have h₀₁ : 0 < moment P 0 1 := by rw [moment_floryStockmayerPMF_zero_one]; positivity
    let pA := inSpotFraction P t
    let pB := outSpotFraction P t
    let αc := floryAlphaCrit n
    let ρ := floryRho f₁ f₃ n
    let r := floryStoichRatio f₁ f₂ f₃ n
    let α := floryBranchingCoeff pA r αc ρ
    pB = r * pA ∧
      (1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔
        criticalInFraction P < pA) ∧
      (1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔ αc < α) ∧
      (branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) < 1 ↔ α < αc) ∧
      (α < αc → giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le) = 0) ∧
      (αc < α → 0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ ht.le)) := by
  intro P h₁₀ h₀₁ pA pB αc ρ r α
  have hP := hasSecondMoments_floryStockmayerPMF hf₁ hf₂ hf₃ hsum n
  have hD_pos := flory_denom_pos_of_ge_two hn hf₃ hA_pos
  have hrad : 0 < moment P 1 1 +
      Real.sqrt ((moment P 0 2 - moment P 0 1) * (moment P 2 0 - moment P 1 0)) := by
    rw [moment_floryStockmayerPMF_one_one, moment_floryStockmayerPMF_zero_two,
      moment_floryStockmayerPMF_zero_one, moment_floryStockmayerPMF_two_zero,
      moment_floryStockmayerPMF_one_zero, zero_add]
    have hid : (4 * f₂ - 2 * f₂) * (4 * f₁ + (n : ℝ) ^ 2 * f₃ - (2 * f₁ + (n : ℝ) * f₃)) =
        4 * f₂ * (f₁ + ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * f₃) := by ring
    rw [hid]
    exact Real.sqrt_pos.mpr (by positivity)
  have hpB : pB = r * pA := by
    dsimp only [pB, r, pA]
    rw [outSpotFraction_eq_mul_inSpotFraction h₁₀ t, floryStoichRatio_def,
      moment_floryStockmayerPMF_one_zero, moment_floryStockmayerPMF_zero_one]
  have hgt_crit : 1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔
      criticalInFraction P < pA :=
    branchingSpectralRadius_evolving_gt_one_iff_in hP h₁₀ h₀₁ hrad ht
  have hchain := flory_gelation_iff_chain hf₁ hf₂ hf₃ hsum hn hf₂_pos hA_pos
    (inSpotFraction_nonneg h₁₀ h₀₁ ht.le)
  have hgt_α : 1 < branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) ↔ αc < α :=
    hgt_crit.trans hchain.2.2
  have hlt_α : branchingSpectralRadius (evolvingDegreePMF P h₁₀ h₀₁ ht.le) < 1 ↔ α < αc := by
    rw [branchingSpectralRadius_evolving_lt_one_iff_in hP h₁₀ h₀₁ hrad ht,
      criticalInFraction_floryStockmayer_eq_alpha hf₁ hf₂ hf₃ hsum hn hf₂_pos hA_pos]
    have hr_pos : 0 < r := by dsimp [r]; rw [floryStoichRatio_def]; positivity
    have hmix_pos : 0 < αc + ρ - αc * ρ := floryAlphaCrit_add_rho_sub_mul_pos hn hf₃ hA_pos
    have hK_pos : 0 < r * (αc + ρ - αc * ρ) := mul_pos hr_pos hmix_pos
    rw [Real.lt_sqrt (inSpotFraction_nonneg h₁₀ h₀₁ ht.le), lt_div_iff₀ hK_pos]
    dsimp only [α]
    rw [floryBranchingCoeff_def, mul_assoc]
  have h2t := hasSecondMoments_evolvingDegreePMF hP h₁₀ h₀₁ ht.le
  have hbal := isEdgeBalanced_evolvingDegreePMF P hP.one_zero hP.zero_one h₁₀ h₀₁ ht.le
  have hμ : 0 < meanDegree (evolvingDegreePMF P h₁₀ h₀₁ ht.le) := by
    rw [meanDegree_evolvingDegreePMF hP.one_zero h₁₀ h₀₁ ht.le]
    exact meanEdges_pos h₀₁ h₁₀ ht
  refine ⟨hpB, hgt_crit, hgt_α, hlt_α, ?_, ?_⟩
  · intro hlt
    exact giantWeakFraction_eq_zero_of_branchingSpectralRadius_lt_one h2t hbal hμ (hlt_α.mpr hlt)
  · intro hgt
    exact giantWeakFraction_pos_of_one_lt_branchingSpectralRadius h2t hbal hμ (hgt_α.mpr hgt)

/-- Concrete evolving-process gelation witness for `floryStockmayer_n3_example`: at
`t_sub = transitionTimeFromIn 1 (5/4) (1/2) > 0`, `c_n(t_sub) = 1 / 2`, `α = 1 / 4 < α_c = 1 / 2`,
and `giantWeakFraction = 0`; at `t_sup = transitionTimeFromIn 1 (5/4) (3/4) > 0`,
`c_n(t_sup) = 3 / 4`, `α = 9 / 16 > α_c = 1 / 2`, and `0 < giantWeakFraction`. -/
theorem floryStockmayer_n3_evolving_witness :
    let hf₁ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hf₂ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hf₃ : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hsum : (1 / 4 : ℝ) + 1 / 2 + 1 / 4 = 1 := by norm_num
    let P := floryStockmayerPMF hf₁ hf₂ hf₃ hsum 3
    have h₁₀ : 0 < moment P 1 0 := by rw [moment_floryStockmayerPMF_one_zero]; norm_num
    have h₀₁ : 0 < moment P 0 1 := by rw [moment_floryStockmayerPMF_zero_one]; norm_num
    let t_sub := transitionTimeFromIn (moment P 0 1) (moment P 1 0) (1 / 2)
    let t_sup := transitionTimeFromIn (moment P 0 1) (moment P 1 0) (3 / 4)
    ∃ hsub : 0 < t_sub, ∃ hsup : 0 < t_sup,
      inSpotFraction P t_sub = 1 / 2 ∧
      floryBranchingCoeff (inSpotFraction P t_sub) (floryStoichRatio (1 / 4) (1 / 2) (1 / 4) 3)
        (floryAlphaCrit 3) (floryRho (1 / 4) (1 / 4) 3) < floryAlphaCrit 3 ∧
      giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ hsub.le) = 0 ∧
      inSpotFraction P t_sup = 3 / 4 ∧
      floryAlphaCrit 3 < floryBranchingCoeff (inSpotFraction P t_sup)
        (floryStoichRatio (1 / 4) (1 / 2) (1 / 4) 3)
        (floryAlphaCrit 3) (floryRho (1 / 4) (1 / 4) 3) ∧
      0 < giantWeakFraction (evolvingDegreePMF P h₁₀ h₀₁ hsup.le) := by
  intro hf₁ hf₂ hf₃ hsum P h₁₀ h₀₁ t_sub t_sup
  have hm10 : moment P 1 0 = 5 / 4 := by
    rw [moment_floryStockmayerPMF_one_zero]; norm_num
  have hm01 : moment P 0 1 = 1 := by
    rw [moment_floryStockmayerPMF_zero_one]; norm_num
  have hne : moment P 0 1 ≠ moment P 1 0 := by rw [hm01, hm10]; norm_num
  have hsub_inv := inSpotFraction_transitionTimeFromIn h₁₀ h₀₁ hne (c := 1 / 2)
    (by norm_num) (by rw [hm01, hm10]; norm_num)
  have hsup_inv := inSpotFraction_transitionTimeFromIn h₁₀ h₀₁ hne (c := 3 / 4)
    (by norm_num) (by rw [hm01, hm10]; norm_num)
  have ht_sub : 0 < t_sub := hsub_inv.2.1 (by norm_num)
  have ht_sup : 0 < t_sup := hsup_inv.2.1 (by norm_num)
  have hev_sub := evolving_floryStockmayer_gelation_iff hf₁ hf₂ hf₃ hsum (by omega : 2 ≤ 3)
    (by norm_num) (by norm_num) ht_sub
  have hev_sup := evolving_floryStockmayer_gelation_iff hf₁ hf₂ hf₃ hsum (by omega : 2 ≤ 3)
    (by norm_num) (by norm_num) ht_sup
  have hcn_sub : inSpotFraction P t_sub = 1 / 2 := hsub_inv.2.2
  have hcn_sup : inSpotFraction P t_sup = 3 / 4 := hsup_inv.2.2
  have hα_sub : floryBranchingCoeff (inSpotFraction P t_sub)
      (floryStoichRatio (1 / 4) (1 / 2) (1 / 4) 3) (floryAlphaCrit 3)
      (floryRho (1 / 4) (1 / 4) 3) < floryAlphaCrit 3 := by
    rw [hcn_sub, floryBranchingCoeff_def, floryStoichRatio_def, floryAlphaCrit_def, floryRho_def]
    norm_num
  have hα_sup : floryAlphaCrit 3 < floryBranchingCoeff (inSpotFraction P t_sup)
      (floryStoichRatio (1 / 4) (1 / 2) (1 / 4) 3) (floryAlphaCrit 3)
      (floryRho (1 / 4) (1 / 4) 3) := by
    rw [hcn_sup, floryBranchingCoeff_def, floryStoichRatio_def, floryAlphaCrit_def, floryRho_def]
    norm_num
  exact ⟨ht_sub, ht_sup, hcn_sub, hα_sub, hev_sub.2.2.2.2.1 hα_sub,
    hcn_sup, hα_sup, hev_sup.2.2.2.2.2 hα_sup⟩

end Papers.arxiv_1607_03793
