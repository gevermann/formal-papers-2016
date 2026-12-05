module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1608_00208.BesselAndProjection

/-!
# The Telescoping Identity for Frame and Scaling Projections

Formalization of Proposition `\label{prop:telleskope}` (`\label{eq:T}`: `I_{J+1} = I_J + F_J`),
its finite telescoping sums, and the corresponding frame-energy telescoping identities for
`L_J(f)` in Section 9 and the Appendix of Xingde Dai, *Equations For Parseval's Frame Wavelets In
$L^2(\mathbb{R}^d)$ With Compact Supports* (`arXiv:1608.00208v1`,
https://arxiv.org/abs/1608.00208).

## Main declarations

* `Papers.arxiv_1608_00208.projI_neg_one_add_projF_neg_one`:
  base-scale identity `I_{-1}(f) + F_{-1}(f) = I_0(f)`.
* `Papers.arxiv_1608_00208.projI_add_one_eq_projI_add_projF`:
  Proposition `prop:telleskope` (`eq:T`): `I_{J+1}(f) = I_J(f) + F_J(f)` for every `J : ℤ`.
* `Papers.arxiv_1608_00208.sum_Ico_projF_eq_projI_sub`,
  `Papers.arxiv_1608_00208.sum_Ico_neg_projF_eq_projI_sub`:
  finite telescoping sums `∑ j ∈ Finset.Ico a b, F_j(f) = I_b(f) - I_a(f)` and the symmetric
  specialization over `Finset.Ico (-J) J`.
* `Papers.arxiv_1608_00208.LJ_add_one_eq_LJ_add_tsum_waveletPsi`,
  `Papers.arxiv_1608_00208.sum_Ico_tsum_waveletPsi_eq_LJ_sub`,
  `Papers.arxiv_1608_00208.sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub`:
  one-step and finite-interval telescoping identities for the scaling energy `L_J(f)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`):
* Section 9 (`\label{prop:telleskope}`, `\label{eq:T}`, lines 1416–1423) and the finite
  telescoping step in the proof of `\label{theom_frame}` (lines 1474–1491).
* Appendix (`\textsc{Proof of Proposition \ref{prop:telleskope}}`, lines 2532–2684).

## Formalization notes

* Section 9 (lines 1479, 1483, and 1488 of `main.tex`) writes `\sum_{j = -J + 1}^{J} F_j =
  I_J - I_{-J}`, which is off by one index relative to Proposition `\ref{prop:telleskope}`
  (`I_{j + 1} - I_j = F_j`); the exact finite telescoping sum over `[ -J, J )` is
  `\sum_{j = -J}^{J - 1} F_j = I_J - I_{-J}` (`Finset.Ico (-J) J`).
-/

public section
noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_1608_00208

section TelescopingIdentity

variable {d : ℕ}

/-! ### 1. Lattice Intertwining and Bessel Reindexing Helpers -/

private lemma ti_mulVec_int_injective {A : Matrix (Fin d) (Fin d) ℤ} (hAne : A.det ≠ 0) :
    Function.Injective (fun k : Fin d → ℤ ↦ A *ᵥ k) := by
  intro k₁ k₂ h
  have h1 := congrArg (A.adjugate *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h1
  ext i
  have hi := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hAne hi

private lemma ti_dilate_inv_translate_dilate {A : Matrix (Fin d) (Fin d) ℤ} (hAne : A.det ≠ 0)
    (k p : Fin d → ℤ) (φ : L2Space d) :
    (dilateIntL2 A ^ (-1 : ℤ))
        (translateL2 (intVec k) (dilateIntL2 A (translateL2 (intVec p) φ))) =
      translateL2 (intVec (p + A *ᵥ k)) φ := by
  have h1 := DFunLike.congr_fun (translateL2_intVec_mul_dilateIntL2 hAne k)
    (translateL2 (intVec p) φ)
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at h1
  rw [h1, zpow_neg_one]
  change (dilateIntL2 A).symm ((dilateIntL2 A) (translateL2 (intVec (A *ᵥ k))
    (translateL2 (intVec p) φ))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, translateL2_add, ← intVec_add,
    add_comm (A *ᵥ k) p]

private lemma ti_neg_one_zpow_even {z : ℤ} (hz : Even z) : (-1 : ℂ) ^ z = 1 := by
  obtain ⟨k, hk⟩ := hz
  rw [hk, ← two_mul, zpow_mul]
  norm_num

private lemma ti_neg_one_zpow_odd {z : ℤ} (hz : Odd z) : (-1 : ℂ) ^ z = -1 := by
  obtain ⟨k, hk⟩ := hz
  rw [hk, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

private lemma ti_neg_one_zpow_add_two_mul (a b : ℤ) :
    (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [zpow_add₀ (by norm_num), zpow_mul]
  norm_num

private lemma ti_hasSum_translate_reindexed {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) (c : (Fin d → ℤ) → ℂ)
    (p q : Fin d → ℤ) :
    let φ := scalingPhi hAexp hAdet hpart hlaw
    let Hset : Set (Fin d → ℤ) := (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))
    let term : (Fin d → ℤ) → L2Space d := fun n ↦
      (Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q)) •
        (⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ)
    HasSum term
      (∑' k : Fin d → ℤ,
        (starRingEnd ℂ (c p) * c q) •
          (⟪translateL2 (intVec (p + A *ᵥ k)) φ, f⟫_ℂ •
            translateL2 (intVec (q + A *ᵥ k)) φ)) ∧
      HasSum (fun k : Fin d → ℤ ↦
          (starRingEnd ℂ (c p) * c q) •
            (⟪translateL2 (intVec (p + A *ᵥ k)) φ, f⟫_ℂ •
              translateL2 (intVec (q + A *ᵥ k)) φ))
        (∑' n : Fin d → ℤ, term n) := by
  intro φ Hset term
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hb0 : IsBesselFamily ℂ (fun n : Fin d → ℤ ↦ translateL2 (intVec n) φ)
      (((2 * (scalingBesselCubeRadius hAexp hAdet hpart hlaw : ℝ) + 1) ^ d) * ‖φ‖ ^ 2) := by
    simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] using
      besselFamily_dilate_translate_scalingPhi hAexp hAdet hpart hlaw 0
  let coeff : (Fin d → ℤ) → ℂ := fun n ↦
    Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q) *
      ⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ
  have hs_inner : Summable (fun n : Fin d → ℤ ↦
      ‖⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ‖ ^ 2) :=
    (Equiv.addLeft (p - q)).summable_iff.mpr (hb0.summable f)
  let C : ℝ := ‖starRingEnd ℂ (c p) * c q‖ ^ 2
  have hs_coeff : Summable (fun n : Fin d → ℤ ↦ ‖coeff n‖ ^ 2) := by
    refine (hs_inner.mul_left C).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    dsimp only [coeff]
    by_cases hn : n - q ∈ Hset
    · rw [Set.indicator_of_mem hn, norm_mul, mul_pow]
    · rw [Set.indicator_of_notMem hn, zero_mul, norm_zero, zero_pow (by norm_num)]
      positivity
  have hc_mem : Memℓp coeff 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [memℓp_gen_iff (by rw [h2]; positivity)]
    simpa only [h2, Real.rpow_two] using hs_coeff
  have hsum_term : HasSum term (hb0.synthesisCLM ⟨coeff, hc_mem⟩) := by
    have hs := hb0.hasSum_synthesisCLM ⟨coeff, hc_mem⟩
    refine hs.congr_fun fun n ↦ ?_
    change term n = coeff n • translateL2 (intVec n) φ
    dsimp only [coeff, term]
    rw [smul_smul]
  let e : (Fin d → ℤ) → (Fin d → ℤ) := fun k ↦ q + A *ᵥ k
  have he_inj : Function.Injective e := fun k₁ k₂ hk ↦
    ti_mulVec_int_injective hAne (add_left_cancel hk)
  have he_zero : ∀ n ∉ Set.range e, term n = 0 := fun n hn ↦ by
    have hnot : n - q ∉ Hset := by
      intro hmem
      obtain ⟨k, hk⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hmem
      exact hn ⟨k, by simp [e, hk]⟩
    dsimp only [term]
    rw [Set.indicator_of_notMem hnot, zero_smul]
  have hsum_k : HasSum (term ∘ e) (hb0.synthesisCLM ⟨coeff, hc_mem⟩) :=
    (he_inj.hasSum_iff he_zero).mpr hsum_term
  have hcomp_eq : term ∘ e = fun k : Fin d → ℤ ↦
      (starRingEnd ℂ (c p) * c q) •
        (⟪translateL2 (intVec (p + A *ᵥ k)) φ, f⟫_ℂ •
          translateL2 (intVec (q + A *ᵥ k)) φ) := by
    funext k
    dsimp only [Function.comp_apply, term, e]
    have hk_mem : (q + A *ᵥ k) - q ∈ Hset := by
      rw [add_sub_cancel_left]
      exact Matrix.mem_intLatticeSubgroup_iff.mpr ⟨k, rfl⟩
    rw [Set.indicator_of_mem hk_mem, show (p - q) + (q + A *ᵥ k) = p + A *ᵥ k by abel]
  rw [hcomp_eq] at hsum_k
  refine ⟨?_, ?_⟩
  · rwa [hsum_k.tsum_eq]
  · rwa [hsum_term.tsum_eq]

private lemma ti_hasSum_expanded_of_expansion {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (f : L2Space d) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (g target : L2Space d)
    (hg : g = ∑ p ∈ S, c p • dilateIntL2 A
      (translateL2 (intVec p) (scalingPhi hAexp hAdet hpart hlaw)))
    (hsum : HasSum (fun k : Fin d → ℤ ↦
        ⟪(dilateIntL2 A ^ (-1 : ℤ)) (translateL2 (intVec k) g), f⟫_ℂ •
          (dilateIntL2 A ^ (-1 : ℤ)) (translateL2 (intVec k) g))
      target) :
    let φ := scalingPhi hAexp hAdet hpart hlaw
    let Hset : Set (Fin d → ℤ) := (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))
    HasSum (fun n : Fin d → ℤ ↦ ∑ p ∈ S, ∑ q ∈ S,
      (Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q)) •
        (⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ))
      target := by
  intro φ Hset
  have hAne : A.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hpair := fun p q ↦ ti_hasSum_translate_reindexed hAexp hAdet hpart hlaw f c p q
  have hsum_k_double : HasSum (fun k : Fin d → ℤ ↦
      ∑ p ∈ S, ∑ q ∈ S,
        (starRingEnd ℂ (c p) * c q) •
          (⟪translateL2 (intVec (p + A *ᵥ k)) φ, f⟫_ℂ •
            translateL2 (intVec (q + A *ᵥ k)) φ))
      (∑ p ∈ S, ∑ q ∈ S, ∑' n : Fin d → ℤ,
        (Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q)) •
          (⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ)) :=
    hasSum_sum fun p _ ↦ hasSum_sum fun q _ ↦ (hpair p q).2
  have hsum_n_double : HasSum (fun n : Fin d → ℤ ↦
      ∑ p ∈ S, ∑ q ∈ S,
        (Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q)) •
          (⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ))
      (∑ p ∈ S, ∑ q ∈ S, ∑' n : Fin d → ℤ,
        (Hset.indicator (fun _ ↦ starRingEnd ℂ (c p) * c q) (n - q)) •
          (⟪translateL2 (intVec ((p - q) + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ)) :=
    hasSum_sum fun p _ ↦ hasSum_sum fun q _ ↦ by
      have ht := (hpair p q).1
      rw [(hpair p q).2.tsum_eq] at ht
      exact ht
  have hfun_eq : (fun k : Fin d → ℤ ↦
      ⟪(dilateIntL2 A ^ (-1 : ℤ)) (translateL2 (intVec k) g), f⟫_ℂ •
        (dilateIntL2 A ^ (-1 : ℤ)) (translateL2 (intVec k) g)) =
      fun k : Fin d → ℤ ↦
        ∑ p ∈ S, ∑ q ∈ S,
          (starRingEnd ℂ (c p) * c q) •
            (⟪translateL2 (intVec (p + A *ᵥ k)) φ, f⟫_ℂ •
              translateL2 (intVec (q + A *ᵥ k)) φ) := by
    funext k
    have huk : (dilateIntL2 A ^ (-1 : ℤ)) (translateL2 (intVec k) g) =
        ∑ p ∈ S, c p • translateL2 (intVec (p + A *ᵥ k)) φ := by
      rw [hg, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, map_smul, ti_dilate_inv_translate_dilate hAne k p φ]
    rw [huk, sum_inner, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hfun_eq] at hsum
  rwa [hsum_k_double.unique hsum] at hsum_n_double

/-! ### 2. Finite-Sum Collapse at Fixed `n` -/

private lemma ti_sum_sub_eq_of_support {S : Finset (Fin d → ℤ)}
    {c₁ c₂ : (Fin d → ℤ) → ℂ} (hc₁ : ∀ x ∉ S, c₁ x = 0)
    (m q : Fin d → ℤ) :
    (∑ p ∈ S, if p - q = m then c₁ p * c₂ q else 0) = c₁ (m + q) * c₂ q := by
  have h1 : (∑ p ∈ S, if p - q = m then c₁ p * c₂ q else 0) =
      ∑ p ∈ S, if p = m + q then c₁ p * c₂ q else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by simp only [sub_eq_iff_eq_add]
  rw [h1, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [hc₁ _ hmem, zero_mul]

private lemma ti_collapse_double_sum {S S₂ : Finset (Fin d → ℤ)}
    {c₁ c₂ : (Fin d → ℤ) → ℂ} (hc₁ : ∀ x ∉ S, c₁ x = 0)
    (hdiff : ∀ p ∈ S, ∀ q ∈ S, p - q ∈ S₂) (Hset : Set (Fin d → ℤ))
    (n : Fin d → ℤ) (v : (Fin d → ℤ) → L2Space d) :
    (∑ p ∈ S, ∑ q ∈ S,
      (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v (p - q)) =
      ∑ m ∈ S₂,
        (∑ q ∈ S, Hset.indicator (fun _ ↦ c₁ (m + q) * c₂ q) (n - q)) • v m := by
  calc (∑ p ∈ S, ∑ q ∈ S, (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v (p - q))
      = ∑ p ∈ S, ∑ q ∈ S, ∑ m ∈ S₂,
          (if p - q = m then (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v m else 0) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hnot ↦ (hnot (hdiff p hp q hq)).elim]
    _ = ∑ p ∈ S, ∑ m ∈ S₂, ∑ q ∈ S,
          (if p - q = m then (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v m else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m ∈ S₂, ∑ p ∈ S, ∑ q ∈ S,
          (if p - q = m then (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v m else 0) :=
        Finset.sum_comm
    _ = ∑ m ∈ S₂, ∑ q ∈ S, ∑ p ∈ S,
          (if p - q = m then (Hset.indicator (fun _ ↦ c₁ p * c₂ q) (n - q)) • v m else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m ∈ S₂, ∑ q ∈ S,
          (Hset.indicator (fun _ ↦ c₁ (m + q) * c₂ q) (n - q)) • v m := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hnq : n - q ∈ Hset
        · simp only [Set.indicator_of_mem hnq]
          have hite : ∀ p ∈ S,
              (if p - q = m then (c₁ p * c₂ q) • v m else 0) =
                (if p - q = m then c₁ p * c₂ q else 0) • v m := fun p _ ↦ by
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hite, ← Finset.sum_smul, ti_sum_sub_eq_of_support hc₁ m q]
        · simp only [Set.indicator_of_notMem hnq, zero_smul]
          exact Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> rfl
    _ = ∑ m ∈ S₂, (∑ q ∈ S, Hset.indicator (fun _ ↦ c₁ (m + q) * c₂ q) (n - q)) • v m :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_smul.symm

private lemma ti_alpha_plus_beta_eq {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) {N₀ : ℕ} (hcube : IsSupportedInCube N₀ h)
    (m n : Fin d → ℤ) :
    let M := waveletCoeffCubeRadius lA N₀
    let S := cubeLattice d M
    let Hset : Set (Fin d → ℤ) := (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))
    (∑ q ∈ S, Hset.indicator (fun _ ↦ starRingEnd ℂ (h (m + q)) * h q) (n - q)) +
      (∑ q ∈ S, Hset.indicator (fun _ ↦
        starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q) (n - q)) =
      if m = 0 then (1 : ℂ) else 0 := by
  intro M S Hset
  have hNM : N₀ ≤ M := by
    dsimp only [M]
    rw [waveletCoeffCubeRadius_def]
    exact Nat.le_add_right _ _
  have hcubeM : IsSupportedInCube M h := fun x hx ↦
    hcube x fun hx0 ↦ hx (cubeLattice_mono hNM hx0)
  have hwc_supp : IsSupportedInCube M (waveletCoeff lA qA h) :=
    isSupportedInCube_waveletCoeff lA qA hcube
  have hwc_term : ∀ q : Fin d → ℤ,
      starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q =
        ((-1 : ℂ) ^ (qA ⬝ᵥ m)) * (h (lA - m - q) * starRingEnd ℂ (h (lA - q))) := by
    intro q
    simp only [waveletCoeff_apply, map_mul, map_zpow₀, map_neg, map_one,
      Complex.conj_conj]
    have hdot : qA ⬝ᵥ (m + q) + qA ⬝ᵥ q = qA ⬝ᵥ m + 2 * (qA ⬝ᵥ q) := by
      rw [dotProduct_add]; ring
    calc ((-1 : ℂ) ^ (qA ⬝ᵥ (m + q)) * h (lA - (m + q))) *
          ((-1 : ℂ) ^ (qA ⬝ᵥ q) * starRingEnd ℂ (h (lA - q)))
        = ((-1 : ℂ) ^ (qA ⬝ᵥ (m + q)) * (-1 : ℂ) ^ (qA ⬝ᵥ q)) *
            (h (lA - m - q) * starRingEnd ℂ (h (lA - q))) := by
          rw [sub_add_eq_sub_sub]; ring
      _ = ((-1 : ℂ) ^ (qA ⬝ᵥ (m + q) + qA ⬝ᵥ q)) *
            (h (lA - m - q) * starRingEnd ℂ (h (lA - q))) := by
          rw [← zpow_add₀ (by norm_num)]
      _ = ((-1 : ℂ) ^ (qA ⬝ᵥ m)) * (h (lA - m - q) * starRingEnd ℂ (h (lA - q))) := by
          rw [hdot, ti_neg_one_zpow_add_two_mul]
  let Aset : Set (Fin d → ℤ) := (fun v ↦ n - v) '' Hset
  let Bset : Set (Fin d → ℤ) := (fun v ↦ lA - m - n + v) '' Hset
  have hmemA : ∀ ℓ : Fin d → ℤ, n - ℓ ∈ Hset ↔ ℓ ∈ Aset := fun ℓ ↦ by
    constructor
    · intro hℓ
      exact ⟨n - ℓ, hℓ, sub_sub_cancel n ℓ⟩
    · rintro ⟨v, hv, rfl⟩
      rw [sub_sub_cancel]
      exact hv
  have hmemB : ∀ ℓ : Fin d → ℤ, n - (lA - m - ℓ) ∈ Hset ↔ ℓ ∈ Bset := fun ℓ ↦ by
    constructor
    · intro hℓ
      refine ⟨n - (lA - m - ℓ), hℓ, ?_⟩
      ext i; dsimp; ring
    · rintro ⟨v, hv, rfl⟩
      have heq : n - (lA - m - (lA - m - n + v)) = v := by ext i; dsimp; ring
      rw [heq]
      exact hv
  have hα_tsum :
      (∑ q ∈ S, Hset.indicator (fun _ ↦ starRingEnd ℂ (h (m + q)) * h q) (n - q)) =
      ∑' ℓ : Fin d → ℤ, Aset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ := by
    have hfin :
        (∑' q : Fin d → ℤ, Hset.indicator (fun _ ↦ starRingEnd ℂ (h (m + q)) * h q) (n - q)) =
        ∑ q ∈ S, Hset.indicator (fun _ ↦ starRingEnd ℂ (h (m + q)) * h q) (n - q) :=
      tsum_eq_sum fun q hq ↦ by
        by_cases hnq : n - q ∈ Hset
        · rw [Set.indicator_of_mem hnq, hcubeM q hq, mul_zero]
        · exact Set.indicator_of_notMem hnq _
    rw [← hfin]
    refine tsum_congr fun ℓ ↦ ?_
    by_cases hℓ : ℓ ∈ Aset
    · rw [Set.indicator_of_mem hℓ, Set.indicator_of_mem ((hmemA ℓ).mpr hℓ), mul_comm]
    · rw [Set.indicator_of_notMem hℓ, Set.indicator_of_notMem (mt (hmemA ℓ).mp hℓ)]
  have hβ_tsum :
      (∑ q ∈ S, Hset.indicator (fun _ ↦
        starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q) (n - q)) =
      ((-1 : ℂ) ^ (qA ⬝ᵥ m)) *
        ∑' ℓ : Fin d → ℤ, Bset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ := by
    have hfin :
        (∑' q : Fin d → ℤ, Hset.indicator (fun _ ↦
          starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q) (n - q)) =
        ∑ q ∈ S, Hset.indicator (fun _ ↦
          starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q) (n - q) :=
      tsum_eq_sum fun q hq ↦ by
        by_cases hnq : n - q ∈ Hset
        · rw [Set.indicator_of_mem hnq, hwc_supp q hq, mul_zero]
        · exact Set.indicator_of_notMem hnq _
    rw [← hfin]
    let σ : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
      ⟨fun ℓ ↦ lA - m - ℓ, fun ℓ ↦ lA - m - ℓ,
        fun ℓ ↦ by ext i; dsimp; ring, fun ℓ ↦ by ext i; dsimp; ring⟩
    rw [← σ.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ ?_
    dsimp only [σ, Equiv.coe_fn_mk]
    have hl1 : lA - m - (lA - m - ℓ) = ℓ := by ext i; dsimp; ring
    have hl2 : lA - (lA - m - ℓ) = m + ℓ := by ext i; dsimp; ring
    by_cases hℓ : ℓ ∈ Bset
    · rw [Set.indicator_of_mem hℓ, Set.indicator_of_mem ((hmemB ℓ).mpr hℓ), hwc_term, hl1, hl2]
    · rw [Set.indicator_of_notMem hℓ, Set.indicator_of_notMem (mt (hmemB ℓ).mp hℓ), mul_zero]
  have hsA : Summable (fun ℓ : Fin d → ℤ ↦
      Aset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ) :=
    summable_of_ne_finset_zero (s := S) fun ℓ hℓ ↦ by
      by_cases hmem : ℓ ∈ Aset
      · rw [Set.indicator_of_mem hmem, hcubeM ℓ hℓ, zero_mul]
      · exact Set.indicator_of_notMem hmem _
  have hsB : Summable (fun ℓ : Fin d → ℤ ↦
      Bset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ) :=
    summable_of_ne_finset_zero (s := S) fun ℓ hℓ ↦ by
      by_cases hmem : ℓ ∈ Bset
      · rw [Set.indicator_of_mem hmem, hcubeM ℓ hℓ, zero_mul]
      · exact Set.indicator_of_notMem hmem _
  rw [hα_tsum, hβ_tsum]
  rcases hpart.mem_or_mem_coset m with hm | hm
  · rw [ti_neg_one_zpow_even (hpart.even_dotProduct_of_mem hm), one_mul, ← hsA.tsum_add hsB]
    obtain ⟨hdisj, hunion⟩ := hpart.sub_coset_partition m hm n
    have hcongr : (∑' ℓ : Fin d → ℤ,
        (Aset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ +
          Bset.indicator (fun ℓ ↦ h ℓ * starRingEnd ℂ (h (m + ℓ))) ℓ)) =
        ∑' ℓ : Fin d → ℤ, h ℓ * starRingEnd ℂ (h (ℓ + m)) := by
      refine tsum_congr fun ℓ ↦ ?_
      have hor : ℓ ∈ Aset ∨ ℓ ∈ Bset := by
        have hmem : ℓ ∈ Aset ∪ Bset := by rw [hunion]; exact Set.mem_univ ℓ
        exact hmem
      rcases hor with hA | hB
      · rw [Set.indicator_of_mem hA, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hA),
          add_zero, add_comm m ℓ]
      · rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hB), Set.indicator_of_mem hB,
          zero_add, add_comm m ℓ]
    rw [hcongr]
    exact hlaw.orthogonality hm
  · rw [ti_neg_one_zpow_odd (hpart.odd_dotProduct_of_mem_coset hm),
      show Bset = Aset from (hpart.sub_coset_eq m hm n).symm]
    have hm0 : m ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp hpart.disjoint_coset (h0 ▸ hm) (Matrix.intLatticeSubgroup A).zero_mem
    rw [ite_eq_right_iff.mpr (fun h0 ↦ (hm0 h0).elim)]
    ring

/-! ### 3. Base-Scale Identity `I_{-1} + F_{-1} = I_0` and Proposition `prop:telleskope` -/

/-- Base-scale telescoping identity `I_{-1}(f) + F_{-1}(f) = I_0(f)`. -/
theorem projI_neg_one_add_projF_neg_one {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (f : L2Space d) :
    projI hAexp hAdet hpart hlaw (-1) f + projF hAexp hAdet hpart hlaw (-1) f =
      projI hAexp hAdet hpart hlaw 0 f := by
  let N₀ := hlaw.exists_cube.choose
  have hcube : IsSupportedInCube N₀ h := hlaw.exists_cube.choose_spec
  let M := waveletCoeffCubeRadius lA N₀
  let S := cubeLattice d M
  let S₂ := cubeLattice d (2 * M)
  let φ := scalingPhi hAexp hAdet hpart hlaw
  let ψ := waveletPsi hAexp hAdet hpart hlaw
  let Hset : Set (Fin d → ℤ) := (Matrix.intLatticeSubgroup A : Set (Fin d → ℤ))
  have hNM : N₀ ≤ M := by
    dsimp only [M]
    rw [waveletCoeffCubeRadius_def]
    exact Nat.le_add_right _ _
  have hcubeM : IsSupportedInCube M h := fun x hx ↦
    hcube x fun hx0 ↦ hx (cubeLattice_mono hNM hx0)
  have hwcM : IsSupportedInCube M (waveletCoeff lA qA h) :=
    isSupportedInCube_waveletCoeff lA qA hcube
  have hφ_exp : φ = ∑ p ∈ S, h p • dilateIntL2 A (translateL2 (intVec p) φ) :=
    scalingPhi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcubeM
  have hψ_exp : ψ =
      ∑ p ∈ S, waveletCoeff lA qA h p • dilateIntL2 A (translateL2 (intVec p) φ) :=
    waveletPsi_eq_sum_cubeLattice hAexp hAdet hpart hlaw hcube
  have hI_neg1 := ti_hasSum_expanded_of_expansion hAexp hAdet hpart hlaw f S h
    φ (projI hAexp hAdet hpart hlaw (-1) f) hφ_exp
    (hasSum_projI hAexp hAdet hpart hlaw (-1) f)
  have hF_neg1 := ti_hasSum_expanded_of_expansion hAexp hAdet hpart hlaw f S
    (waveletCoeff lA qA h) ψ (projF hAexp hAdet hpart hlaw (-1) f) hψ_exp
    (hasSum_projF hAexp hAdet hpart hlaw (-1) f)
  have hcomb := hI_neg1.add hF_neg1
  have hdiff : ∀ p ∈ S, ∀ q ∈ S, p - q ∈ S₂ := fun p hp q hq ↦ by
    rw [mem_cubeLattice_iff] at hp hq ⊢
    intro i
    have hpi := hp i
    have hqi := hq i
    simp only [Pi.sub_apply]
    push_cast
    omega
  have hc_h : ∀ x ∉ S, starRingEnd ℂ (h x) = 0 := fun x hx ↦ by
    rw [hcubeM x hx, map_zero]
  have hc_wc : ∀ x ∉ S, starRingEnd ℂ (waveletCoeff lA qA h x) = 0 := fun x hx ↦ by
    rw [hwcM x hx, map_zero]
  have hcomb' : HasSum
      (fun n : Fin d → ℤ ↦ ⟪translateL2 (intVec n) φ, f⟫_ℂ • translateL2 (intVec n) φ)
      (projI hAexp hAdet hpart hlaw (-1) f + projF hAexp hAdet hpart hlaw (-1) f) := by
    refine hcomb.congr_fun fun n ↦ ?_
    let v : (Fin d → ℤ) → L2Space d := fun m ↦
      ⟪translateL2 (intVec (m + n)) φ, f⟫_ℂ • translateL2 (intVec n) φ
    have h1 := ti_collapse_double_sum (c₂ := h) hc_h hdiff Hset n v
    have h2 := ti_collapse_double_sum (c₂ := waveletCoeff lA qA h) hc_wc hdiff Hset n v
    change ⟪translateL2 (intVec n) φ, f⟫_ℂ • translateL2 (intVec n) φ =
      (∑ p ∈ S, ∑ q ∈ S,
        (Hset.indicator (fun _ ↦ starRingEnd ℂ (h p) * h q) (n - q)) • v (p - q)) +
      (∑ p ∈ S, ∑ q ∈ S,
        (Hset.indicator (fun _ ↦
          starRingEnd ℂ (waveletCoeff lA qA h p) * waveletCoeff lA qA h q) (n - q)) •
          v (p - q))
    symm
    rw [h1, h2, ← Finset.sum_add_distrib]
    have h3 : ∑ m ∈ S₂,
        ((∑ q ∈ S, Hset.indicator (fun _ ↦ starRingEnd ℂ (h (m + q)) * h q) (n - q)) • v m +
          (∑ q ∈ S, Hset.indicator (fun _ ↦
            starRingEnd ℂ (waveletCoeff lA qA h (m + q)) * waveletCoeff lA qA h q)
              (n - q)) • v m) =
        ∑ m ∈ S₂, (if m = 0 then (1 : ℂ) else 0) • v m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← add_smul, ti_alpha_plus_beta_eq hpart hlaw hcube m n]
    rw [h3]
    have h4 : ∑ m ∈ S₂, (if m = 0 then (1 : ℂ) else 0) • v m =
        ∑ m ∈ S₂, if m = 0 then v m else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [h4, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot (zero_mem_cubeLattice d (2 * M))).elim)]
    simp [v]
  have hI0 := hasSum_projI hAexp hAdet hpart hlaw 0 f
  simp only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] at hI0
  exact hcomb'.unique hI0

private lemma ti_dilate_zpow_frame_eq (A : Matrix (Fin d) (Fin d) ℤ) (φ₀ : L2Space d)
    (T : ℤ → L2Space d → L2Space d)
    (hT : ∀ (J : ℤ) (g : L2Space d),
      HasSum (fun k : Fin d → ℤ ↦
        ⟪(dilateIntL2 A ^ J) (translateL2 (intVec k) φ₀), g⟫_ℂ •
          (dilateIntL2 A ^ J) (translateL2 (intVec k) φ₀)) (T J g))
    (K M : ℤ) (f : L2Space d) :
    (dilateIntL2 A ^ K) (T M ((dilateIntL2 A ^ (-K)) f)) = T (K + M) f := by
  let U := dilateIntL2 A ^ K
  let Uinv := dilateIntL2 A ^ (-K)
  have hmap := U.toLinearIsometry.toContinuousLinearMap.hasSum (hT M (Uinv f))
  have hterm : (fun k : Fin d → ℤ ↦
      U.toLinearIsometry.toContinuousLinearMap
        (⟪(dilateIntL2 A ^ M) (translateL2 (intVec k) φ₀), Uinv f⟫_ℂ •
          (dilateIntL2 A ^ M) (translateL2 (intVec k) φ₀))) =
      fun k : Fin d → ℤ ↦
        ⟪(dilateIntL2 A ^ (K + M)) (translateL2 (intVec k) φ₀), f⟫_ℂ •
          (dilateIntL2 A ^ (K + M)) (translateL2 (intVec k) φ₀) := by
    funext k
    change U _ = _
    rw [map_smul]
    have hvec : U ((dilateIntL2 A ^ M) (translateL2 (intVec k) φ₀)) =
        (dilateIntL2 A ^ (K + M)) (translateL2 (intVec k) φ₀) := by
      change ((dilateIntL2 A ^ K) * (dilateIntL2 A ^ M)) _ = _
      rw [← zpow_add]
    have hUUinv : U (Uinv f) = f := by
      change ((dilateIntL2 A ^ K) * (dilateIntL2 A ^ (-K))) f = f
      rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
    have hinn : ⟪(dilateIntL2 A ^ M) (translateL2 (intVec k) φ₀), Uinv f⟫_ℂ =
        ⟪(dilateIntL2 A ^ (K + M)) (translateL2 (intVec k) φ₀), f⟫_ℂ := by
      rw [← U.inner_map_map, hvec, hUUinv]
    rw [hvec, hinn]
  rw [hterm] at hmap
  exact hmap.unique (hT (K + M) f)

/-- **Two-scale telescoping identity**: `I_{J + 1}(f) = I_J(f) + F_J(f)` for every `J : ℤ` and
`f ∈ L²(ℝ^d)`. -/
theorem projI_add_one_eq_projI_add_projF {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    projI hAexp hAdet hpart hlaw (J + 1) f =
      projI hAexp hAdet hpart hlaw J f + projF hAexp hAdet hpart hlaw J f := by
  have hbase := congrArg (dilateIntL2 A ^ (J + 1))
    (projI_neg_one_add_projF_neg_one hAexp hAdet hpart hlaw ((dilateIntL2 A ^ (-(J + 1))) f))
  have hI1 := ti_dilate_zpow_frame_eq A (scalingPhi hAexp hAdet hpart hlaw)
    (fun j g ↦ projI hAexp hAdet hpart hlaw j g)
    (fun j g ↦ hasSum_projI hAexp hAdet hpart hlaw j g) (J + 1) (-1) f
  have hI0 := ti_dilate_zpow_frame_eq A (scalingPhi hAexp hAdet hpart hlaw)
    (fun j g ↦ projI hAexp hAdet hpart hlaw j g)
    (fun j g ↦ hasSum_projI hAexp hAdet hpart hlaw j g) (J + 1) 0 f
  have hF1 := ti_dilate_zpow_frame_eq A (waveletPsi hAexp hAdet hpart hlaw)
    (fun j g ↦ projF hAexp hAdet hpart hlaw j g)
    (fun j g ↦ hasSum_projF hAexp hAdet hpart hlaw j g) (J + 1) (-1) f
  rw [map_add, hI1, hF1, hI0] at hbase
  simpa only [add_neg_cancel_right, add_zero] using hbase.symm

/-! ### 4. Finite Telescoping Sums and Frame-Energy Identities -/

private lemma ti_sum_Ico_eq_sub {G : Type*} [AddCommGroup G] (F I : ℤ → G)
    (hstep : ∀ j : ℤ, I (j + 1) = I j + F j) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, F j = I b - I a := by
  have hnat : ∀ n : ℕ, ∑ j ∈ Finset.Ico a (a + n), F j = I (a + n) - I a := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hins : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + n) (Finset.Ico a (a + n)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : (a + (n : ℤ)) ∉ Finset.Ico a (a + n) := by simp
      rw [hins, Finset.sum_insert hnot, ih, show a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 by omega,
        hstep (a + n)]
      abel
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hb]
  exact hnat (b - a).toNat

/-- Finite telescoping identity for the wavelet frame operator:
`∑ j ∈ Finset.Ico a b, F_j(f) = I_b(f) - I_a(f)` for `a ≤ b`. -/
theorem sum_Ico_projF_eq_projI_sub {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) {a b : ℤ} (hab : a ≤ b) (f : L2Space d) :
    ∑ j ∈ Finset.Ico a b, projF hAexp hAdet hpart hlaw j f =
      projI hAexp hAdet hpart hlaw b f - projI hAexp hAdet hpart hlaw a f :=
  ti_sum_Ico_eq_sub (fun j ↦ projF hAexp hAdet hpart hlaw j f)
    (fun j ↦ projI hAexp hAdet hpart hlaw j f)
    (fun j ↦ projI_add_one_eq_projI_add_projF hAexp hAdet hpart hlaw j f) hab

/-- Symmetric finite telescoping identity over `[-J, J)`:
`∑ j ∈ Finset.Ico (-J) J, F_j(f) = I_J(f) - I_{-J}(f)` for `0 ≤ J`. -/
theorem sum_Ico_neg_projF_eq_projI_sub {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) {J : ℤ} (hJ : 0 ≤ J) (f : L2Space d) :
    ∑ j ∈ Finset.Ico (-J) J, projF hAexp hAdet hpart hlaw j f =
      projI hAexp hAdet hpart hlaw J f - projI hAexp hAdet hpart hlaw (-J) f :=
  sum_Ico_projF_eq_projI_sub hAexp hAdet hpart hlaw (by omega) f

/-- One-step energy telescoping identity:
`L_{J + 1}(f) = L_J(f) + ∑' ℓ, ‖⟪f, D_A^J T_ℓ ψ⟫_ℂ‖²`. -/
theorem LJ_add_one_eq_LJ_add_tsum_waveletPsi {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) (J : ℤ) (f : L2Space d) :
    LJ hAexp hAdet hpart hlaw (J + 1) f =
      LJ hAexp hAdet hpart hlaw J f +
        ∑' l : Fin d → ℤ,
          ‖⟪f, (dilateIntL2 A ^ J) (translateL2 (intVec l)
            (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2 := by
  have hinner := congrArg (fun x : L2Space d ↦ ⟪x, f⟫_ℂ)
    (projI_add_one_eq_projI_add_projF hAexp hAdet hpart hlaw J f)
  rw [inner_add_left, inner_projI_eq_LJ, inner_projI_eq_LJ, inner_projF_eq_tsum,
    ← Complex.ofReal_add] at hinner
  exact Complex.ofReal_injective hinner

/-- Finite-interval energy telescoping identity:
`∑ j ∈ Finset.Ico a b, ∑' ℓ, ‖⟪f, D_A^j T_ℓ ψ⟫_ℂ‖² = L_b(f) - L_a(f)` for `a ≤ b`. -/
theorem sum_Ico_tsum_waveletPsi_eq_LJ_sub {A : Matrix (Fin d) (Fin d) ℤ} {lA qA : Fin d → ℤ}
    {h : (Fin d → ℤ) → ℂ} (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive)
    (hAdet : A.det.natAbs = 2) (hpart : IsPartitionTriple A lA qA)
    (hlaw : IsFiniteLawtonSolution A h) {a b : ℤ} (hab : a ≤ b) (f : L2Space d) :
    ∑ j ∈ Finset.Ico a b,
      ∑' l : Fin d → ℤ,
        ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l)
          (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2 =
      LJ hAexp hAdet hpart hlaw b f - LJ hAexp hAdet hpart hlaw a f :=
  ti_sum_Ico_eq_sub
    (fun j ↦ ∑' l : Fin d → ℤ,
      ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l)
        (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2)
    (fun j ↦ LJ hAexp hAdet hpart hlaw j f)
    (fun j ↦ LJ_add_one_eq_LJ_add_tsum_waveletPsi hAexp hAdet hpart hlaw j f) hab

/-- Symmetric natural-number specialization of `sum_Ico_tsum_waveletPsi_eq_LJ_sub`:
`∑ j ∈ Finset.Ico (-(J : ℤ)) J, ∑' ℓ, ‖⟪f, D_A^j T_ℓ ψ⟫_ℂ‖² = L_J(f) - L_{-J}(f)`. -/
theorem sum_Ico_neg_nat_tsum_waveletPsi_eq_LJ_sub {A : Matrix (Fin d) (Fin d) ℤ}
    {lA qA : Fin d → ℤ} {h : (Fin d → ℤ) → ℂ}
    (hAexp : (A.map (Int.castRingHom ℝ)).IsExpansive) (hAdet : A.det.natAbs = 2)
    (hpart : IsPartitionTriple A lA qA) (hlaw : IsFiniteLawtonSolution A h)
    (J : ℕ) (f : L2Space d) :
    ∑ j ∈ Finset.Ico (-(J : ℤ)) J,
      ∑' l : Fin d → ℤ,
        ‖⟪f, (dilateIntL2 A ^ j) (translateL2 (intVec l)
          (waveletPsi hAexp hAdet hpart hlaw))⟫_ℂ‖ ^ 2 =
      LJ hAexp hAdet hpart hlaw J f - LJ hAexp hAdet hpart hlaw (-J) f :=
  sum_Ico_tsum_waveletPsi_eq_LJ_sub hAexp hAdet hpart hlaw (by omega) f

end TelescopingIdentity

end Papers.arxiv_1608_00208
