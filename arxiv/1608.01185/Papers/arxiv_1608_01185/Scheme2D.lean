module

/- Source paper attribution (adapted work):
   Adapted from: Sethupathy Subramanian, Udaya Kumar, "Stable Galerkin Finite Element Scheme for
   the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields",
   arXiv:1608.01185v2 (2016; revised 2026-06-04), https://arxiv.org/abs/1608.01185,
   DOI: 10.1049/iet-smt.2016.0162.
   Copyright: Postprint subject to Institution of Engineering and Technology Copyright
   (Copyright (c) 2016 the author(s) / IET); licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source text; no endorsement
   by the original authors or copyright holder is implied.
-/

public import PaperLib.Analysis.ZTransform.Separable
public import Papers.arxiv_1608_01185.Scheme2DWeakForm

/-!
# Two-Dimensional Input Profiles, 2D Z-Transform System, and Assembly Witness

Formalization of the 2D input field profiles and 2D bilateral Z-transform coupled
difference-equation system in Section 2.2 of Subramanian–Kumar (`arXiv:1608.01185v2`, lines
148–252):

1. **2D input magnetic field profiles (`lines 158–160`)**:
   the rectangular pulse profile `Papers.arxiv_1608_01185.rectPulseField2D` and smooth circular
   Gaussian profile `Papers.arxiv_1608_01185.circGaussianField2D`, with continuity, boundedness,
   radial decay, and `Papers.arxiv_1608_01185.liftYZ` embedding.
2. **2D bilateral Z-transform stencils, polynomial symbols, and Z-domain equations**:
   the eight stencils `[S1]`, `[Q2]`, `[S2]`, `[S3]`, `[Q1]`, `[M1]`, `[R1]`, `[N1]` built via
   `Complex.outerStencil2D`, exact symbol identities (Eqs. (19)–(20), (23)–(26), (31)–(32)), and
   full Z-domain equivalence for Eqs. (16), (18), (21)–(22), and (29)–(30).
3. **Concrete nontrivial 2D `Q_1` assembly witness**:
   `M = 2`, quadratic fields verifying weak-form cell integrals, Kronecker matrix products, and
   9-point discrete stencils simultaneously.

## Main declarations

* `Papers.arxiv_1608_01185.rectPulseField2D`, `Papers.arxiv_1608_01185.circGaussianField2D`,
  `Papers.arxiv_1608_01185.continuous_circGaussianField2D`,
  `Papers.arxiv_1608_01185.abs_circGaussianField2D_le`,
  `Papers.arxiv_1608_01185.circGaussianField2D_decay`,
  `Papers.arxiv_1608_01185.liftYZ_appliedField_apply`.
* `Papers.arxiv_1608_01185.cMass1D`, `Papers.arxiv_1608_01185.cStiff1D`,
  `Papers.arxiv_1608_01185.cDiff1D`,
  `Papers.arxiv_1608_01185.cAvg1D`, `Papers.arxiv_1608_01185.s1Stencil2D`,
  `Papers.arxiv_1608_01185.q2Stencil2D`,
  `Papers.arxiv_1608_01185.s2Stencil2D`, `Papers.arxiv_1608_01185.s3Stencil2D`,
  `Papers.arxiv_1608_01185.q1Stencil2D`, `Papers.arxiv_1608_01185.m1Stencil2D`,
  `Papers.arxiv_1608_01185.r1Stencil2D`, `Papers.arxiv_1608_01185.n1Stencil2D`.
* `Papers.arxiv_1608_01185.symS1`, `Papers.arxiv_1608_01185.symQ2`,
  `Papers.arxiv_1608_01185.symS2`,
  `Papers.arxiv_1608_01185.symS3`, `Papers.arxiv_1608_01185.symQ1`,
  `Papers.arxiv_1608_01185.symM1`,
  `Papers.arxiv_1608_01185.symR1`, `Papers.arxiv_1608_01185.symN1`,
  `Papers.arxiv_1608_01185.symS1_eq`,
  `Papers.arxiv_1608_01185.symQ2_eq_factor`, `Papers.arxiv_1608_01185.symS2_eq_factor`,
  `Papers.arxiv_1608_01185.symS3_eq_factor`, `Papers.arxiv_1608_01185.symQ1_eq_factor`,
  `Papers.arxiv_1608_01185.symM1_eq_factor`, `Papers.arxiv_1608_01185.symR1_eq_factor`,
  `Papers.arxiv_1608_01185.symN1_eq_factor`.
* `Papers.arxiv_1608_01185.liftNat2D`, `Papers.arxiv_1608_01185.zTransform2D_2dazz1`,
  `Papers.arxiv_1608_01185.zTransform2D_2dazzc1`,
  `Papers.arxiv_1608_01185.zTransform2D_2dphizc1g`,
  `Papers.arxiv_1608_01185.zTransform2D_2dayzc1g`,
  `Papers.arxiv_1608_01185.zTransform2D_2dphizc1`,
  `Papers.arxiv_1608_01185.zTransform2D_2dayzc1`,
  `Papers.arxiv_1608_01185.fem2D_assembly_concrete_witness`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 2.2 (lines 148–252):
input field profiles (lines 158–160), Eqs. (16)–(20) (lines 184–204),
Eqs. (21)–(26) (lines 209–219), and Eqs. (29)–(32) (lines 243–251).

## Formalization notes

None (the coupled elimination discrepancy at Eqs. (36)–(38) is treated in
`Papers.arxiv_1608_01185.Scheme2DTransfer`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Complex Filter Matrix MeasureTheory Topology
open scoped intervalIntegral Kronecker Matrix

/-! ### 1. 2D Input Magnetic Field Profiles -/

section InputProfiles2D

/-- Rectangular pulse input magnetic field profile (`B` for `|z| ≤ a` and `|y| ≤ b`, `0`
elsewhere). -/
noncomputable def rectPulseField2D (B a b y z : ℝ) : ℝ :=
  if |z| ≤ a ∧ |y| ≤ b then B else 0

theorem rectPulseField2D_def (B a b y z : ℝ) :
    rectPulseField2D B a b y z = if |z| ≤ a ∧ |y| ≤ b then B else 0 := rfl

@[simp, grind =]
theorem rectPulseField2D_apply (B a b y z : ℝ) :
    rectPulseField2D B a b y z = if |z| ≤ a ∧ |y| ≤ b then B else 0 := rfl

/-- On `-b ≤ y ≤ b` and `-a ≤ z ≤ a`, `rectPulseField2D` equals `B`. -/
theorem rectPulseField2D_eq_of_mem {B a b y z : ℝ} (hz1 : -a ≤ z) (hz2 : z ≤ a)
    (hy1 : -b ≤ y) (hy2 : y ≤ b) : rectPulseField2D B a b y z = B := by
  simp [abs_le.mpr ⟨hz1, hz2⟩, abs_le.mpr ⟨hy1, hy2⟩]

/-- Outside the rectangle `|z| ≤ a ∧ |y| ≤ b`, `rectPulseField2D` vanishes. -/
theorem rectPulseField2D_eq_zero_of_not_mem (B : ℝ) {a b y z : ℝ} (h : ¬ (|z| ≤ a ∧ |y| ≤ b)) :
    rectPulseField2D B a b y z = 0 := by
  simp [h]

/-- Pointwise bound `|rectPulseField2D B a b y z| ≤ |B|`. -/
theorem abs_rectPulseField2D_le (B a b y z : ℝ) :
    |rectPulseField2D B a b y z| ≤ |B| := by
  rw [rectPulseField2D_def]; split_ifs
  · exact le_rfl
  · simp

/-- Smooth circular Gaussian falloff input profile (`B` for `r ≤ R`,
`B * exp(-((r - R) / (0.5 * R)) ^ 2)` for `r > R`, where `r = √(y² + z²)`). -/
noncomputable def circGaussianField2D (B R y z : ℝ) : ℝ :=
  let r := Real.sqrt (y ^ 2 + z ^ 2)
  if r ≤ R then B else B * Real.exp (-(((r - R) / (0.5 * R)) ^ 2))

theorem circGaussianField2D_def (B R y z : ℝ) :
    circGaussianField2D B R y z =
      let r := Real.sqrt (y ^ 2 + z ^ 2)
      if r ≤ R then B else B * Real.exp (-(((r - R) / (0.5 * R)) ^ 2)) := rfl

@[simp, grind =]
theorem circGaussianField2D_of_le (B : ℝ) {R y z : ℝ} (hr : Real.sqrt (y ^ 2 + z ^ 2) ≤ R) :
    circGaussianField2D B R y z = B := by
  simp [circGaussianField2D_def, hr]

/-- Outside radius `R`, `circGaussianField2D` decays as a radial Gaussian. -/
theorem circGaussianField2D_of_gt (B : ℝ) {R y z : ℝ} (hr : R < Real.sqrt (y ^ 2 + z ^ 2)) :
    circGaussianField2D B R y z =
      B * Real.exp (-(((Real.sqrt (y ^ 2 + z ^ 2) - R) / (0.5 * R)) ^ 2)) := by
  simp [circGaussianField2D_def, not_le.mpr hr]

/-- The circular Gaussian profile `circGaussianField2D B R` is globally continuous on `ℝ × ℝ`. -/
theorem continuous_circGaussianField2D (B R : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ circGaussianField2D B R p.1 p.2) := by
  let r : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hr_cont : Continuous r :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hg_cont : Continuous fun p : ℝ × ℝ ↦ B * Real.exp (-(((r p - R) / (0.5 * R)) ^ 2)) :=
    continuous_const.mul
      (Real.continuous_exp.comp
        ((((hr_cont.sub continuous_const).div_const (0.5 * R)).pow 2).neg))
  refine Continuous.if (fun p hp ↦ ?_) continuous_const hg_cont
  have hfr : r p = R := by
    change p ∈ frontier {q : ℝ × ℝ | r q ≤ R} at hp
    have hcl : p ∈ closure {q : ℝ × ℝ | r q ≤ R} := hp.1
    have hle : r p ≤ R := (isClosed_le hr_cont continuous_const).closure_subset hcl
    have hnot : ¬ r p < R := by
      intro hlt
      have hopen : IsOpen {q : ℝ × ℝ | r q < R} := isOpen_lt hr_cont continuous_const
      have hsub : {q : ℝ × ℝ | r q < R} ⊆ {q : ℝ × ℝ | r q ≤ R} :=
        Set.ofPred_subset_ofPred.mpr fun _ hq ↦ le_of_lt hq
      exact hp.2 (interior_maximal hsub hopen hlt)
    exact le_antisymm hle (not_lt.mp hnot)
  simp [r, hfr]

/-- Pointwise bound `|circGaussianField2D B R y z| ≤ |B|`. -/
theorem abs_circGaussianField2D_le (B R y z : ℝ) :
    |circGaussianField2D B R y z| ≤ |B| := by
  rw [circGaussianField2D_def]; dsimp only; split_ifs
  · exact le_rfl
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(((Real.sqrt (y ^ 2 + z ^ 2) - R) / (0.5 * R)) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    exact mul_le_of_le_one_right (abs_nonneg B) hexp

/-- For `0 < R`, `circGaussianField2D B R y z → 0` as `√(y² + z²) → ∞`. -/
theorem circGaussianField2D_decay (B : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∃ M > R, ∀ y z : ℝ, M ≤ Real.sqrt (y ^ 2 + z ^ 2) →
      |circGaussianField2D B R y z| < ε := by
  intro ε hε
  by_cases hB : B = 0
  · refine ⟨R + 1, by linarith, fun y z _ ↦ ?_⟩
    subst hB; simp [circGaussianField2D_def, hε]
  · have hBpos : 0 < |B| := abs_pos.mpr hB
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * |B|))))
    set T : ℝ := max 1 K
    refine ⟨R + (0.5 * R) * Real.sqrt T, lt_add_of_pos_right R (by positivity), fun y z hyz ↦ ?_⟩
    set r : ℝ := Real.sqrt (y ^ 2 + z ^ 2)
    have hRr : R < r := by
      have hpos : 0 < (0.5 * R) * Real.sqrt T := by positivity
      linarith
    rw [circGaussianField2D_of_gt B hRr, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff : Real.sqrt T ≤ (r - R) / (0.5 * R) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsq : T ≤ ((r - R) / (0.5 * R)) ^ 2 := by
      calc T = (Real.sqrt T) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ((r - R) / (0.5 * R)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    have hexp : Real.exp (-(((r - R) / (0.5 * R)) ^ 2)) < ε / (2 * |B|) :=
      hK (((r - R) / (0.5 * R)) ^ 2) ((le_max_right 1 K).trans hsq)
    calc |B| * Real.exp (-(((r - R) / (0.5 * R)) ^ 2))
        < |B| * (ε / (2 * |B|)) := mul_lt_mul_of_pos_left hexp hBpos
      _ = ε / 2 := by field_simp [hBpos.ne']
      _ < ε := by linarith

/-- Embedding a 2D planar applied field `B_x(y, z)` into `Vec3` matches
`WithLp.toLp 2 ![liftYZ B_x p, 0, 0]`. -/
theorem liftYZ_appliedField_apply (B_x : ℝ → ℝ → ℝ) (p : Vec3) :
    WithLp.toLp 2 ![liftYZ B_x p, 0, 0] = WithLp.toLp 2 ![B_x (p 1) (p 2), 0, 0] := rfl

end InputProfiles2D

/-! ### 2. 2D Z-Transform Stencils, Polynomial Symbols, and Coupled System -/

section ZTransform2DStencils

/-- Centered 1D 3-point mass stencil `(1, 4, 1)` on `ℤ →₀ ℂ`. -/
noncomputable def cMass1D : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) 4 + Finsupp.single (1 : ℤ) 1
/-- Centered 1D 3-point stiffness stencil `(1, -2, 1)` on `ℤ →₀ ℂ`. -/
noncomputable def cStiff1D : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) (-2) + Finsupp.single (1 : ℤ) 1
/-- Centered 1D central-difference stencil `(-1, 0, 1)` on `ℤ →₀ ℂ`. -/
noncomputable def cDiff1D : ℤ →₀ ℂ := Finsupp.single (-1 : ℤ) (-1) + Finsupp.single (1 : ℤ) 1
/-- Centered 1D elemental-average stencil `(1, 2, 1)` on `ℤ →₀ ℂ`. -/
noncomputable def cAvg1D : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) 2 + Finsupp.single (1 : ℤ) 1

theorem cMass1D_def : cMass1D =
    Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) 4 + Finsupp.single (1 : ℤ) 1 := rfl
theorem cStiff1D_def : cStiff1D =
    Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) (-2) + Finsupp.single (1 : ℤ) 1 := rfl
theorem cDiff1D_def : cDiff1D = Finsupp.single (-1 : ℤ) (-1) + Finsupp.single (1 : ℤ) 1 := rfl
theorem cAvg1D_def : cAvg1D =
    Finsupp.single (-1 : ℤ) 1 + Finsupp.single (0 : ℤ) 2 + Finsupp.single (1 : ℤ) 1 := rfl

private lemma support_subset_three {c : ℤ →₀ ℂ}
    (hc : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → k ≠ 1 → c k = 0) : c.support ⊆ {-1, 0, 1} := fun k hk ↦ by
  by_contra h
  have h' : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  exact (Finsupp.mem_support_iff.mp hk) (hc k h'.1 h'.2.1 h'.2.2)

private lemma cMass1D_supp : cMass1D.support ⊆ {-1, 0, 1} :=
  support_subset_three fun k h1 h2 h3 ↦ by simp [cMass1D_def, h1, h2, h3]
private lemma cStiff1D_supp : cStiff1D.support ⊆ {-1, 0, 1} :=
  support_subset_three fun k h1 h2 h3 ↦ by simp [cStiff1D_def, h1, h2, h3]
private lemma cDiff1D_supp : cDiff1D.support ⊆ {-1, 0, 1} :=
  support_subset_three fun k h1 _ h3 ↦ by simp [cDiff1D_def, h1, h3]
private lemma cAvg1D_supp : cAvg1D.support ⊆ {-1, 0, 1} :=
  support_subset_three fun k h1 h2 h3 ↦ by simp [cAvg1D_def, h1, h2, h3]

private lemma sum_three_int (f : ℤ → ℂ) :
    (∑ k ∈ ({-1, 0, 1} : Finset ℤ), f k) = f (-1) + f 0 + f 1 := by
  have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by norm_num
  have hm1 : (-1 : ℤ) ∉ insert (0 : ℤ) ({1} : Finset ℤ) := by norm_num
  rw [Finset.sum_insert hm1, Finset.sum_insert h01, Finset.sum_singleton, add_assoc]

private lemma symbol1D_three {c : ℤ →₀ ℂ} (hc : c.support ⊆ {-1, 0, 1}) {z : ℂ} (hz : z ≠ 0) :
    ∑ j ∈ c.support, c j * z ^ j = z⁻¹ * (c 1 * z ^ 2 + c 0 * z + c (-1)) := by
  rw [Finset.sum_subset hc fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj],
    sum_three_int, _root_.zpow_neg_one, zpow_zero, zpow_one]
  field_simp [hz]; ring

private lemma stencilSymbol2D_smul (a : ℂ) (c : (ℤ × ℤ) →₀ ℂ) (zₙ zₘ : ℂ) :
    stencilSymbol2D (a • c) zₙ zₘ = a * stencilSymbol2D c zₙ zₘ := by
  simp only [stencilSymbol2D_def, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul : (a • c).support ⊆ c.support) fun p _ hp ↦ by
    rw [Finsupp.notMem_support_iff.mp hp, zero_mul, zero_mul]]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change (a * c p) * zₙ ^ p.1 * zₘ ^ p.2 = a * (c p * zₙ ^ p.1 * zₘ ^ p.2); ring

private lemma stencilApply2D_smul_coeff (a : ℂ) (c : (ℤ × ℤ) →₀ ℂ) (u : ℤ → ℤ → ℂ) (n m : ℤ) :
    stencilApply2D (a • c) u n m = a * stencilApply2D c u n m := by
  simp only [stencilApply2D_apply, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul : (a • c).support ⊆ c.support) fun p _ hp ↦ by
    rw [Finsupp.notMem_support_iff.mp hp, zero_mul]]
  exact Finset.sum_congr rfl fun p _ ↦ by change (a * c p) * u _ _ = _; ring

/-- Complex 9-point Laplacian stencil `[S1]` constructed via `outerStencil2D`. -/
noncomputable def s1Stencil2D : (ℤ × ℤ) →₀ ℂ :=
  (1 / 2 : ℂ) • (outerStencil2D cStiff1D cMass1D + outerStencil2D cMass1D cStiff1D)
/-- Complex 9-point `z`-convection stencil `[Q2]` constructed via `outerStencil2D`. -/
noncomputable def q2Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cDiff1D cMass1D
/-- Complex 4-corner mixed-derivative stencil `[S2]` constructed via `outerStencil2D`. -/
noncomputable def s2Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cDiff1D cDiff1D
/-- Complex 9-point `y`-stiffness stencil `[S3]` constructed via `outerStencil2D`. -/
noncomputable def s3Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cMass1D cStiff1D
/-- Complex 9-point `y`-derivative stencil `[Q1]` constructed via `outerStencil2D`. -/
noncomputable def q1Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cMass1D cDiff1D
/-- Complex 9-point `Q_1` mass stencil `[M1]` constructed via `outerStencil2D`. -/
noncomputable def m1Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cMass1D cMass1D
/-- Complex 9-point elemental-average `y`-derivative stencil `[R1]`. -/
noncomputable def r1Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cAvg1D cDiff1D
/-- Complex 9-point elemental-average mass stencil `[N1]` constructed via `outerStencil2D`. -/
noncomputable def n1Stencil2D : (ℤ × ℤ) →₀ ℂ := outerStencil2D cAvg1D cAvg1D

theorem s1Stencil2D_def : s1Stencil2D =
    (1 / 2 : ℂ) • (outerStencil2D cStiff1D cMass1D + outerStencil2D cMass1D cStiff1D) := rfl
theorem q2Stencil2D_def : q2Stencil2D = outerStencil2D cDiff1D cMass1D := rfl
theorem s2Stencil2D_def : s2Stencil2D = outerStencil2D cDiff1D cDiff1D := rfl
theorem s3Stencil2D_def : s3Stencil2D = outerStencil2D cMass1D cStiff1D := rfl
theorem q1Stencil2D_def : q1Stencil2D = outerStencil2D cMass1D cDiff1D := rfl
theorem m1Stencil2D_def : m1Stencil2D = outerStencil2D cMass1D cMass1D := rfl
theorem r1Stencil2D_def : r1Stencil2D = outerStencil2D cAvg1D cDiff1D := rfl
theorem n1Stencil2D_def : n1Stencil2D = outerStencil2D cAvg1D cAvg1D := rfl

/-- Bivariate polynomial symbol `[S1](zₙ, zₘ)` of the 9-point Laplacian stencil. -/
def symS1 (zₙ zₘ : ℂ) : ℂ :=
  zₙ ^ 2 * zₘ ^ 2 + zₙ * zₘ ^ 2 + zₘ ^ 2 + zₙ ^ 2 * zₘ - 8 * zₙ * zₘ + zₘ + zₙ ^ 2 + zₙ + 1
/-- Bivariate polynomial symbol `[Q2](zₙ, zₘ)` of the 9-point `z`-convection stencil. -/
def symQ2 (zₙ zₘ : ℂ) : ℂ := zₙ ^ 2 * zₘ ^ 2 - zₘ ^ 2 + 4 * zₙ ^ 2 * zₘ - 4 * zₘ + zₙ ^ 2 - 1
/-- Bivariate polynomial symbol `[S2](zₙ, zₘ)` of the 4-corner mixed-derivative stencil. -/
def symS2 (zₙ zₘ : ℂ) : ℂ := zₙ ^ 2 * zₘ ^ 2 - zₘ ^ 2 - zₙ ^ 2 + 1
/-- Bivariate polynomial symbol `[S3](zₙ, zₘ)` of the 9-point `y`-stiffness stencil. -/
def symS3 (zₙ zₘ : ℂ) : ℂ :=
  zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 - 2 * zₙ ^ 2 * zₘ - 8 * zₙ * zₘ - 2 * zₘ +
    zₙ ^ 2 + 4 * zₙ + 1
/-- Bivariate polynomial symbol `[Q1](zₙ, zₘ)` of the 9-point `y`-derivative stencil. -/
def symQ1 (zₙ zₘ : ℂ) : ℂ := zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 - zₙ ^ 2 - 4 * zₙ - 1
/-- Bivariate polynomial symbol `[M1](zₙ, zₘ)` of the 9-point `Q_1` mass stencil. -/
def symM1 (zₙ zₘ : ℂ) : ℂ :=
  zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 + 4 * zₙ ^ 2 * zₘ + 16 * zₙ * zₘ + 4 * zₘ +
    zₙ ^ 2 + 4 * zₙ + 1
/-- Bivariate polynomial symbol `[R1](zₙ, zₘ)` of the elemental-average `y`-derivative stencil. -/
def symR1 (zₙ zₘ : ℂ) : ℂ := zₙ ^ 2 * zₘ ^ 2 + 2 * zₙ * zₘ ^ 2 + zₘ ^ 2 - zₙ ^ 2 - 2 * zₙ - 1
/-- Bivariate polynomial symbol `[N1](zₙ, zₘ)` of the elemental-average mass stencil. -/
def symN1 (zₙ zₘ : ℂ) : ℂ :=
  zₙ ^ 2 * zₘ ^ 2 + 2 * zₙ * zₘ ^ 2 + zₘ ^ 2 + 2 * zₙ ^ 2 * zₘ + 4 * zₙ * zₘ + 2 * zₘ +
    zₙ ^ 2 + 2 * zₙ + 1

theorem symS1_def (zₙ zₘ : ℂ) : symS1 zₙ zₘ =
    zₙ ^ 2 * zₘ ^ 2 + zₙ * zₘ ^ 2 + zₘ ^ 2 + zₙ ^ 2 * zₘ - 8 * zₙ * zₘ + zₘ + zₙ ^ 2 + zₙ + 1 := rfl
theorem symQ2_def (zₙ zₘ : ℂ) :
    symQ2 zₙ zₘ = zₙ ^ 2 * zₘ ^ 2 - zₘ ^ 2 + 4 * zₙ ^ 2 * zₘ - 4 * zₘ + zₙ ^ 2 - 1 := rfl
theorem symS2_def (zₙ zₘ : ℂ) : symS2 zₙ zₘ = zₙ ^ 2 * zₘ ^ 2 - zₘ ^ 2 - zₙ ^ 2 + 1 := rfl
theorem symS3_def (zₙ zₘ : ℂ) : symS3 zₙ zₘ =
    zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 - 2 * zₙ ^ 2 * zₘ - 8 * zₙ * zₘ - 2 * zₘ +
      zₙ ^ 2 + 4 * zₙ + 1 := rfl
theorem symQ1_def (zₙ zₘ : ℂ) :
    symQ1 zₙ zₘ = zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 - zₙ ^ 2 - 4 * zₙ - 1 := rfl
theorem symM1_def (zₙ zₘ : ℂ) : symM1 zₙ zₘ =
    zₙ ^ 2 * zₘ ^ 2 + 4 * zₙ * zₘ ^ 2 + zₘ ^ 2 + 4 * zₙ ^ 2 * zₘ + 16 * zₙ * zₘ + 4 * zₘ +
      zₙ ^ 2 + 4 * zₙ + 1 := rfl
theorem symR1_def (zₙ zₘ : ℂ) :
    symR1 zₙ zₘ = zₙ ^ 2 * zₘ ^ 2 + 2 * zₙ * zₘ ^ 2 + zₘ ^ 2 - zₙ ^ 2 - 2 * zₙ - 1 := rfl
theorem symN1_def (zₙ zₘ : ℂ) : symN1 zₙ zₘ =
    zₙ ^ 2 * zₘ ^ 2 + 2 * zₙ * zₘ ^ 2 + zₘ ^ 2 + 2 * zₙ ^ 2 * zₘ + 4 * zₙ * zₘ + 2 * zₘ +
      zₙ ^ 2 + 2 * zₙ + 1 := rfl

/-- Two-term tensor factorization of `2 * symS1 zₙ zₘ`. -/
theorem symS1_eq (zₙ zₘ : ℂ) : 2 * symS1 zₙ zₘ =
    (zₙ ^ 2 - 2 * zₙ + 1) * (zₘ ^ 2 + 4 * zₘ + 1) +
      (zₙ ^ 2 + 4 * zₙ + 1) * (zₘ ^ 2 - 2 * zₘ + 1) := by rw [symS1]; ring
/-- Separable factorization of `symQ2 zₙ zₘ`. -/
theorem symQ2_eq_factor (zₙ zₘ : ℂ) :
    symQ2 zₙ zₘ = (zₙ ^ 2 - 1) * (zₘ ^ 2 + 4 * zₘ + 1) := by rw [symQ2]; ring
/-- Separable factorization of `symS2 zₙ zₘ`. -/
theorem symS2_eq_factor (zₙ zₘ : ℂ) :
    symS2 zₙ zₘ = (zₙ ^ 2 - 1) * (zₘ ^ 2 - 1) := by rw [symS2]; ring
/-- Separable factorization of `symS3 zₙ zₘ`. -/
theorem symS3_eq_factor (zₙ zₘ : ℂ) :
    symS3 zₙ zₘ = (zₙ ^ 2 + 4 * zₙ + 1) * (zₘ ^ 2 - 2 * zₘ + 1) := by rw [symS3]; ring
/-- Separable factorization of `symQ1 zₙ zₘ`. -/
theorem symQ1_eq_factor (zₙ zₘ : ℂ) :
    symQ1 zₙ zₘ = (zₙ ^ 2 + 4 * zₙ + 1) * (zₘ ^ 2 - 1) := by rw [symQ1]; ring
/-- Separable factorization of `symM1 zₙ zₘ`. -/
theorem symM1_eq_factor (zₙ zₘ : ℂ) :
    symM1 zₙ zₘ = (zₙ ^ 2 + 4 * zₙ + 1) * (zₘ ^ 2 + 4 * zₘ + 1) := by rw [symM1]; ring
/-- Separable factorization of `symR1 zₙ zₘ`. -/
theorem symR1_eq_factor (zₙ zₘ : ℂ) :
    symR1 zₙ zₘ = (zₙ ^ 2 + 2 * zₙ + 1) * (zₘ ^ 2 - 1) := by rw [symR1]; ring
/-- Separable factorization of `symN1 zₙ zₘ`. -/
theorem symN1_eq_factor (zₙ zₘ : ℂ) :
    symN1 zₙ zₘ = (zₙ ^ 2 + 2 * zₙ + 1) * (zₘ ^ 2 + 2 * zₘ + 1) := by rw [symN1]; ring

private lemma mul_symbol_outer {a b : ℤ →₀ ℂ}
    (ha : a.support ⊆ {-1, 0, 1}) (hb : b.support ⊆ {-1, 0, 1})
    {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D (outerStencil2D a b) zₙ zₘ =
      (a 1 * zₙ ^ 2 + a 0 * zₙ + a (-1)) * (b 1 * zₘ ^ 2 + b 0 * zₘ + b (-1)) := by
  rw [stencilSymbol2D_outerStencil2D, symbol1D_three ha hzₙ, symbol1D_three hb hzₘ]
  field_simp [hzₙ, hzₘ]

/-- Shifting `s1Stencil2D` symbol by `zₙ * zₘ` recovers `symS1 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_s1 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D s1Stencil2D zₙ zₘ = symS1 zₙ zₘ := by
  rw [s1Stencil2D, stencilSymbol2D_smul, stencilSymbol2D_add, mul_left_comm, mul_add,
    mul_symbol_outer cStiff1D_supp cMass1D_supp hzₙ hzₘ,
    mul_symbol_outer cMass1D_supp cStiff1D_supp hzₙ hzₘ, symS1]
  simp [cStiff1D_def, cMass1D_def]; ring

/-- Shifting `q2Stencil2D` symbol by `zₙ * zₘ` recovers `symQ2 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_q2 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D q2Stencil2D zₙ zₘ = symQ2 zₙ zₘ := by
  rw [q2Stencil2D, mul_symbol_outer cDiff1D_supp cMass1D_supp hzₙ hzₘ, symQ2]
  simp [cDiff1D_def, cMass1D_def]; ring

/-- Shifting `s2Stencil2D` symbol by `zₙ * zₘ` recovers `symS2 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_s2 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D s2Stencil2D zₙ zₘ = symS2 zₙ zₘ := by
  rw [s2Stencil2D, mul_symbol_outer cDiff1D_supp cDiff1D_supp hzₙ hzₘ, symS2]
  simp [cDiff1D_def]; ring

/-- Shifting `s3Stencil2D` symbol by `zₙ * zₘ` recovers `symS3 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_s3 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D s3Stencil2D zₙ zₘ = symS3 zₙ zₘ := by
  rw [s3Stencil2D, mul_symbol_outer cMass1D_supp cStiff1D_supp hzₙ hzₘ, symS3]
  simp [cMass1D_def, cStiff1D_def]; ring

/-- Shifting `q1Stencil2D` symbol by `zₙ * zₘ` recovers `symQ1 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_q1 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D q1Stencil2D zₙ zₘ = symQ1 zₙ zₘ := by
  rw [q1Stencil2D, mul_symbol_outer cMass1D_supp cDiff1D_supp hzₙ hzₘ, symQ1]
  simp [cMass1D_def, cDiff1D_def]; ring

/-- Shifting `m1Stencil2D` symbol by `zₙ * zₘ` recovers `symM1 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_m1 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D m1Stencil2D zₙ zₘ = symM1 zₙ zₘ := by
  rw [m1Stencil2D, mul_symbol_outer cMass1D_supp cMass1D_supp hzₙ hzₘ, symM1]
  simp [cMass1D_def]; ring

/-- Shifting `r1Stencil2D` symbol by `zₙ * zₘ` recovers `symR1 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_r1 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D r1Stencil2D zₙ zₘ = symR1 zₙ zₘ := by
  rw [r1Stencil2D, mul_symbol_outer cAvg1D_supp cDiff1D_supp hzₙ hzₘ, symR1]
  simp [cAvg1D_def, cDiff1D_def]; ring

/-- Shifting `n1Stencil2D` symbol by `zₙ * zₘ` recovers `symN1 zₙ zₘ`. -/
theorem mul_stencilSymbol2D_n1 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    zₙ * zₘ * stencilSymbol2D n1Stencil2D zₙ zₘ = symN1 zₙ zₘ := by
  rw [n1Stencil2D, mul_symbol_outer cAvg1D_supp cAvg1D_supp hzₙ hzₘ, symN1]
  simp [cAvg1D_def]; ring

/-- Embed a nonnegative-grid sequence `u : ℕ → ℕ → ℝ` into `ℤ → ℤ → ℂ` (zero off `ℕ × ℕ`). -/
def liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℤ) : ℂ :=
  if 0 ≤ i ∧ 0 ≤ j then (u i.toNat j.toNat : ℂ) else 0

theorem liftNat2D_def (u : ℕ → ℕ → ℝ) (i j : ℤ) :
    liftNat2D u i j = if 0 ≤ i ∧ 0 ≤ j then (u i.toNat j.toNat : ℂ) else 0 := rfl

@[simp]
theorem liftNat2D_natCast (u : ℕ → ℕ → ℝ) (a b : ℕ) :
    liftNat2D u a b = (u a b : ℂ) := by simp [liftNat2D_def]

private lemma stencilApply2D_outer_three {a b : ℤ →₀ ℂ}
    (ha : a.support ⊆ {-1, 0, 1}) (hb : b.support ⊆ {-1, 0, 1})
    (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D (outerStencil2D a b) (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      a (-1) * (b (-1) * (u i j : ℂ) + b 0 * (u i (j + 1) : ℂ) + b 1 * (u i (j + 2) : ℂ)) +
        a 0 * (b (-1) * (u (i + 1) j : ℂ) + b 0 * (u (i + 1) (j + 1) : ℂ) +
          b 1 * (u (i + 1) (j + 2) : ℂ)) +
        a 1 * (b (-1) * (u (i + 2) j : ℂ) + b 0 * (u (i + 2) (j + 1) : ℂ) +
          b 1 * (u (i + 2) (j + 2) : ℂ)) := by
  rw [stencilApply2D_apply, outerStencil2D_support,
    Finset.sum_subset (Finset.product_subset_product ha hb) fun p _ hp ↦ by
      rw [outerStencil2D_apply]
      have h0 : a p.1 * b p.2 = 0 := by
        by_contra hne
        exact hp (Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne),
          Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩)
      simp [h0],
    Finset.sum_product]
  simp_rw [outerStencil2D_apply, sum_three_int]
  have hn0 : (i + 1 : ℤ) + (-1 : ℤ) = (i : ℕ) := by omega
  have hn1 : (i + 1 : ℤ) + 0 = ((i + 1 : ℕ) : ℤ) := by omega
  have hn2 : (i + 1 : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) := by omega
  have hm0 : (j + 1 : ℤ) + (-1 : ℤ) = (j : ℕ) := by omega
  have hm1 : (j + 1 : ℤ) + 0 = ((j + 1 : ℕ) : ℤ) := by omega
  have hm2 : (j + 1 : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by omega
  simp only [hn0, hn1, hn2, hm0, hm1, hm2, liftNat2D_natCast]; ring

/-- Applying `s1Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilS1Real`. -/
theorem stencilApply2D_s1_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D s1Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilS1Real u i j : ℂ) := by
  rw [s1Stencil2D, stencilApply2D_smul_coeff, stencilApply2D_add_coeff]
  simp only [Pi.add_apply]
  rw [stencilApply2D_outer_three cStiff1D_supp cMass1D_supp,
    stencilApply2D_outer_three cMass1D_supp cStiff1D_supp, stencilS1Real_def]
  simp [cStiff1D_def, cMass1D_def]; ring

/-- Applying `q2Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilQ2Real`. -/
theorem stencilApply2D_q2_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D q2Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilQ2Real u i j : ℂ) := by
  rw [q2Stencil2D, stencilApply2D_outer_three cDiff1D_supp cMass1D_supp, stencilQ2Real_def]
  simp [cDiff1D_def, cMass1D_def]; ring

/-- Applying `s2Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilS2Real`. -/
theorem stencilApply2D_s2_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D s2Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilS2Real u i j : ℂ) := by
  rw [s2Stencil2D, stencilApply2D_outer_three cDiff1D_supp cDiff1D_supp, stencilS2Real_def]
  simp [cDiff1D_def]; ring

/-- Applying `s3Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilS3Real`. -/
theorem stencilApply2D_s3_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D s3Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilS3Real u i j : ℂ) := by
  rw [s3Stencil2D, stencilApply2D_outer_three cMass1D_supp cStiff1D_supp, stencilS3Real_def]
  simp [cMass1D_def, cStiff1D_def]; ring

/-- Applying `q1Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilQ1Real`. -/
theorem stencilApply2D_q1_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D q1Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilQ1Real u i j : ℂ) := by
  rw [q1Stencil2D, stencilApply2D_outer_three cMass1D_supp cDiff1D_supp, stencilQ1Real_def]
  simp [cMass1D_def, cDiff1D_def]; ring

/-- Applying `m1Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilM1Real`. -/
theorem stencilApply2D_m1_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D m1Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilM1Real u i j : ℂ) := by
  rw [m1Stencil2D, stencilApply2D_outer_three cMass1D_supp cMass1D_supp, stencilM1Real_def]
  simp [cMass1D_def]; ring

/-- Applying `r1Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilR1Real`. -/
theorem stencilApply2D_r1_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D r1Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilR1Real u i j : ℂ) := by
  rw [r1Stencil2D, stencilApply2D_outer_three cAvg1D_supp cDiff1D_supp, stencilR1Real_def]
  simp [cAvg1D_def, cDiff1D_def]; ring

/-- Applying `n1Stencil2D` to `liftNat2D u` at `(i + 1, j + 1)` matches `stencilN1Real`. -/
theorem stencilApply2D_n1_liftNat2D (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilApply2D n1Stencil2D (liftNat2D u) (i + 1 : ℤ) (j + 1 : ℤ) =
      (stencilN1Real u i j : ℂ) := by
  rw [n1Stencil2D, stencilApply2D_outer_three cAvg1D_supp cAvg1D_supp, stencilN1Real_def]
  simp [cAvg1D_def]; ring

private lemma zTransform2D_stencil_comb3 {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (a₁ a₂ a₃ b : ℂ) (S₁ S₂ S₃ S₄ : (ℤ × ℤ) →₀ ℂ) (X₁ X₂ X₃ Y : ℤ → ℤ → ℂ)
    (hX₁ : zTransform2DSummable X₁ zₙ zₘ) (hX₂ : zTransform2DSummable X₂ zₙ zₘ)
    (hX₃ : zTransform2DSummable X₃ zₙ zₘ) (hY : zTransform2DSummable Y zₙ zₘ)
    (heq : ∀ n m : ℤ,
      a₁ * stencilApply2D S₁ X₁ n m + a₂ * stencilApply2D S₂ X₂ n m -
        a₃ * stencilApply2D S₃ X₃ n m = b * stencilApply2D S₄ Y n m) :
    a₁ * stencilSymbol2D S₁ zₙ zₘ * zTransform2D X₁ zₙ zₘ +
      a₂ * stencilSymbol2D S₂ zₙ zₘ * zTransform2D X₂ zₙ zₘ -
      a₃ * stencilSymbol2D S₃ zₙ zₘ * zTransform2D X₃ zₙ zₘ =
      b * stencilSymbol2D S₄ zₙ zₘ * zTransform2D Y zₙ zₘ := by
  have s₁ := (zTransform2DSummable_stencilApply2D S₁ hzₙ hzₘ hX₁).const_mul a₁
  have s₂ := (zTransform2DSummable_stencilApply2D S₂ hzₙ hzₘ hX₂).const_mul a₂
  have s₃ := (zTransform2DSummable_stencilApply2D S₃ hzₙ hzₘ hX₃).const_mul a₃
  have hzt := zTransform2D_congr heq (z₁ := zₙ) (z₂ := zₘ)
  rw [show (fun m n ↦ a₁ * stencilApply2D S₁ X₁ m n + a₂ * stencilApply2D S₂ X₂ m n -
      a₃ * stencilApply2D S₃ X₃ m n) =
      (fun m n ↦ a₁ * stencilApply2D S₁ X₁ m n) + (fun m n ↦ a₂ * stencilApply2D S₂ X₂ m n) -
      (fun m n ↦ a₃ * stencilApply2D S₃ X₃ m n) from rfl,
    zTransform2D_sub (s₁.add s₂) s₃, zTransform2D_add s₁ s₂, zTransform2D_const_mul,
    zTransform2D_const_mul, zTransform2D_const_mul, zTransform2D_const_mul,
    zTransform2D_stencilApply2D S₁ hzₙ hzₘ hX₁, zTransform2D_stencilApply2D S₂ hzₙ hzₘ hX₂,
    zTransform2D_stencilApply2D S₃ hzₙ hzₘ hX₃, zTransform2D_stencilApply2D S₄ hzₙ hzₘ hY] at hzt
  linear_combination hzt

/-- **2D Z-transform of the discrete `A_z` equation in Laurent form**. -/
theorem zTransform2D_2dazz1 (Pe u_z : ℝ) {ϕ A_z : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAz : zTransform2DSummable A_z zₙ zₘ)
    (heq : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D ϕ n m -
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_z n m = 0) :
    ((Pe / (6 * u_z) : ℝ) : ℂ) *
        (zₙ * zₘ - zₙ⁻¹ * zₘ + 4 * zₙ - 4 * zₙ⁻¹ + zₙ * zₘ⁻¹ - zₙ⁻¹ * zₘ⁻¹) *
        zTransform2D ϕ zₙ zₘ -
      (1 / 3 : ℂ) *
        (zₙ * zₘ + zₘ + zₙ⁻¹ * zₘ + zₙ - 8 + zₙ⁻¹ + zₙ * zₘ⁻¹ + zₘ⁻¹ + zₙ⁻¹ * zₘ⁻¹) *
        zTransform2D A_z zₙ zₘ = 0 := by
  have h3 := zTransform2D_stencil_comb3 hzₙ hzₘ ((Pe / (6 * u_z) : ℝ) : ℂ) 0 (1 / 3) 0
    q2Stencil2D q2Stencil2D s1Stencil2D s1Stencil2D ϕ ϕ A_z A_z hϕ hϕ hAz hAz fun n m ↦ by
      simpa using heq n m
  have hq2 : stencilSymbol2D q2Stencil2D zₙ zₘ =
      zₙ * zₘ - zₙ⁻¹ * zₘ + 4 * zₙ - 4 * zₙ⁻¹ + zₙ * zₘ⁻¹ - zₙ⁻¹ * zₘ⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero hzₙ hzₘ)
    rw [mul_stencilSymbol2D_q2 hzₙ hzₘ, symQ2]; field_simp [hzₙ, hzₘ]
  have hs1 : stencilSymbol2D s1Stencil2D zₙ zₘ =
      zₙ * zₘ + zₘ + zₙ⁻¹ * zₘ + zₙ - 8 + zₙ⁻¹ + zₙ * zₘ⁻¹ + zₘ⁻¹ + zₙ⁻¹ * zₘ⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero hzₙ hzₘ)
    rw [mul_stencilSymbol2D_s1 hzₙ hzₘ, symS1]; field_simp [hzₙ, hzₘ]
  rw [hq2, hs1] at h3; simpa using h3

/-- **2D Z-transform of the discrete `A_z` GFEM equation**:
`(Pe / (6 u_z)) [Q2] ϕ - (1 / 3) [S1] A_z = 0`. -/
theorem zTransform2D_2dazzc1 (Pe u_z : ℝ) {ϕ A_z : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAz : zTransform2DSummable A_z zₙ zₘ)
    (heq : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D ϕ n m -
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_z n m = 0) :
    ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ2 zₙ zₘ * zTransform2D ϕ zₙ zₘ -
      (1 / 3 : ℂ) * symS1 zₙ zₘ * zTransform2D A_z zₙ zₘ = 0 := by
  have h3 := zTransform2D_stencil_comb3 hzₙ hzₘ ((Pe / (6 * u_z) : ℝ) : ℂ) 0 (1 / 3) 0
    q2Stencil2D q2Stencil2D s1Stencil2D s1Stencil2D ϕ ϕ A_z A_z hϕ hϕ hAz hAz fun n m ↦ by
      simpa using heq n m
  have hmul := congrArg (fun w ↦ zₙ * zₘ * w) h3
  rw [← mul_stencilSymbol2D_q2 hzₙ hzₘ, ← mul_stencilSymbol2D_s1 hzₙ hzₘ]
  linear_combination hmul

/-- **2D Z-transform of the discrete Galerkin `ϕ` equation**:
`(1 / 3)[S1] ϕ + (u_z / 4)[S2] A_y - (u_z / 6)[S3] A_z = (u_z Δz / 12)[Q1] B_x`. -/
theorem zTransform2D_2dphizc1g (u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (heq : ∀ n m : ℤ,
      (1 / 3 : ℂ) * stencilApply2D s1Stencil2D ϕ n m +
        ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D A_y n m -
        ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D A_z n m =
      ((u_z * Δz / 12 : ℝ) : ℂ) * stencilApply2D q1Stencil2D B_x n m) :
    (1 / 3 : ℂ) * symS1 zₙ zₘ * zTransform2D ϕ zₙ zₘ +
      ((u_z / 4 : ℝ) : ℂ) * symS2 zₙ zₘ * zTransform2D A_y zₙ zₘ -
      ((u_z / 6 : ℝ) : ℂ) * symS3 zₙ zₘ * zTransform2D A_z zₙ zₘ =
    ((u_z * Δz / 12 : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D B_x zₙ zₘ := by
  have hmul := congrArg (fun w ↦ zₙ * zₘ * w)
    (zTransform2D_stencil_comb3 hzₙ hzₘ (1 / 3) ((u_z / 4 : ℝ) : ℂ) ((u_z / 6 : ℝ) : ℂ)
      ((u_z * Δz / 12 : ℝ) : ℂ) s1Stencil2D s2Stencil2D s3Stencil2D q1Stencil2D ϕ A_y A_z B_x
      hϕ hAy hAz hBx heq)
  rw [← mul_stencilSymbol2D_s1 hzₙ hzₘ, ← mul_stencilSymbol2D_s2 hzₙ hzₘ,
    ← mul_stencilSymbol2D_s3 hzₙ hzₘ, ← mul_stencilSymbol2D_q1 hzₙ hzₘ]
  linear_combination hmul

/-- **2D Z-transform of the discrete proposed `ϕ` equation**:
`(1 / 3)[S1] ϕ + (u_z / 4)[S2] A_y - (u_z / 6)[S3] A_z = (u_z Δz / 8)[R1] B_x`. -/
theorem zTransform2D_2dphizc1 (u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (heq : ∀ n m : ℤ,
      (1 / 3 : ℂ) * stencilApply2D s1Stencil2D ϕ n m +
        ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D A_y n m -
        ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D A_z n m =
      ((u_z * Δz / 8 : ℝ) : ℂ) * stencilApply2D r1Stencil2D B_x n m) :
    (1 / 3 : ℂ) * symS1 zₙ zₘ * zTransform2D ϕ zₙ zₘ +
      ((u_z / 4 : ℝ) : ℂ) * symS2 zₙ zₘ * zTransform2D A_y zₙ zₘ -
      ((u_z / 6 : ℝ) : ℂ) * symS3 zₙ zₘ * zTransform2D A_z zₙ zₘ =
    ((u_z * Δz / 8 : ℝ) : ℂ) * symR1 zₙ zₘ * zTransform2D B_x zₙ zₘ := by
  have hmul := congrArg (fun w ↦ zₙ * zₘ * w)
    (zTransform2D_stencil_comb3 hzₙ hzₘ (1 / 3) ((u_z / 4 : ℝ) : ℂ) ((u_z / 6 : ℝ) : ℂ)
      ((u_z * Δz / 8 : ℝ) : ℂ) s1Stencil2D s2Stencil2D s3Stencil2D r1Stencil2D ϕ A_y A_z B_x
      hϕ hAy hAz hBx heq)
  rw [← mul_stencilSymbol2D_s1 hzₙ hzₘ, ← mul_stencilSymbol2D_s2 hzₙ hzₘ,
    ← mul_stencilSymbol2D_s3 hzₙ hzₘ, ← mul_stencilSymbol2D_r1 hzₙ hzₘ]
  linear_combination hmul

private lemma zTransform2D_2day_rhs_gen (Pe u_z bRhs : ℝ) (S_rhs : (ℤ × ℤ) →₀ ℂ)
    {ϕ A_y A_z B_x : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (heq : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
      (bRhs : ℂ) * stencilApply2D S_rhs B_x n m) :
    ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D ϕ zₙ zₘ +
      (-(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ) *
        zTransform2D A_y zₙ zₘ -
      ((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D A_z zₙ zₘ =
    (bRhs : ℂ) * (zₙ * zₘ * stencilSymbol2D S_rhs zₙ zₘ) * zTransform2D B_x zₙ zₘ := by
  let S_Ay : (ℤ × ℤ) →₀ ℂ := -(1 / 3 : ℂ) • s1Stencil2D + ((Pe / 6 : ℝ) : ℂ) • q2Stencil2D
  have hAy_eq : ∀ n m : ℤ, stencilApply2D S_Ay A_y n m =
      -(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m := fun n m ↦ by
    dsimp only [S_Ay]
    rw [stencilApply2D_add_coeff]; simp only [Pi.add_apply]
    rw [stencilApply2D_smul_coeff, stencilApply2D_smul_coeff]
  have h3 := zTransform2D_stencil_comb3 hzₙ hzₘ ((Pe / (6 * u_z) : ℝ) : ℂ) 1 ((Pe / 6 : ℝ) : ℂ)
    (bRhs : ℂ) q1Stencil2D S_Ay q1Stencil2D S_rhs ϕ A_y A_z B_x hϕ hAy hAz hBx fun n m ↦ by
      simpa only [one_mul, hAy_eq] using heq n m
  have hsym_Ay : zₙ * zₘ * stencilSymbol2D S_Ay zₙ zₘ =
      -(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ := by
    dsimp only [S_Ay]
    rw [stencilSymbol2D_add, stencilSymbol2D_smul, stencilSymbol2D_smul, mul_add,
      mul_left_comm (zₙ * zₘ), mul_left_comm (zₙ * zₘ),
      mul_stencilSymbol2D_s1 hzₙ hzₘ, mul_stencilSymbol2D_q2 hzₙ hzₘ]
  have hmul := congrArg (fun w ↦ zₙ * zₘ * w) h3
  rw [← mul_stencilSymbol2D_q1 hzₙ hzₘ, ← hsym_Ay]
  linear_combination hmul

/-- **2D Z-transform of the discrete Galerkin `A_y` equation** equating the coupled LHS stencil
combination to `(Pe Δz / 18) * symM1 zₙ zₘ * zTransform2D B_x zₙ zₘ`. -/
theorem zTransform2D_2dayzc1g (Pe u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (heq : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
      ((Pe * Δz / 18 : ℝ) : ℂ) * stencilApply2D m1Stencil2D B_x n m) :
    ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D ϕ zₙ zₘ +
      (-(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ) *
        zTransform2D A_y zₙ zₘ -
      ((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D A_z zₙ zₘ =
    ((Pe * Δz / 18 : ℝ) : ℂ) * symM1 zₙ zₘ * zTransform2D B_x zₙ zₘ := by
  have h := zTransform2D_2day_rhs_gen Pe u_z (Pe * Δz / 18) m1Stencil2D hzₙ hzₘ hϕ hAy hAz hBx heq
  rwa [mul_stencilSymbol2D_m1 hzₙ hzₘ] at h

/-- **2D Z-transform of the discrete proposed `A_y` equation** equating the coupled LHS stencil
combination to `(Pe Δz / 8) * symN1 zₙ zₘ * zTransform2D B_x zₙ zₘ`. -/
theorem zTransform2D_2dayzc1 (Pe u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ} {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (heq : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
      ((Pe * Δz / 8 : ℝ) : ℂ) * stencilApply2D n1Stencil2D B_x n m) :
    ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D ϕ zₙ zₘ +
      (-(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ) *
        zTransform2D A_y zₙ zₘ -
      ((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ * zTransform2D A_z zₙ zₘ =
    ((Pe * Δz / 8 : ℝ) : ℂ) * symN1 zₙ zₘ * zTransform2D B_x zₙ zₘ := by
  have h := zTransform2D_2day_rhs_gen Pe u_z (Pe * Δz / 8) n1Stencil2D hzₙ hzₘ hϕ hAy hAz hBx heq
  rwa [mul_stencilSymbol2D_n1 hzₙ hzₘ] at h

end ZTransform2DStencils

/-! ### 3. Concrete Nontrivial 2D `Q_1` Assembly Witness -/

section ConcreteWitness2D

/-- **Concrete nontrivial 2D `Q_1` FEM assembly witness (`m = 2, Δz = 1 / 4, Pe = 2`)**:
verifies cell flux conservation, Kronecker matrix equivalence, weak-form stencil equivalence, and
strict separation between Galerkin and proposed RHS projections on `B_x k l = k² (l + 1)`. -/
theorem fem2D_assembly_concrete_witness :
    let m : ℕ := 2
    let Δz : ℝ := 1 / 4
    let μ : ℝ := 4
    let σ : ℝ := 2
    let u_z : ℝ := 2
    let B_x : ℕ → ℕ → ℝ := fun k l ↦ (k : ℝ) ^ 2 * ((l : ℝ) + 1)
    let u_int : Fin m × Fin m → ℝ := fun q ↦ ((q.1.1 : ℝ) + 1) * ((q.2.1 : ℝ) + 1)
    let p₀ : Fin m × Fin m := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
    pecletNumber μ σ u_z Δz = 2 ∧
      (∫ z in gridNode1D 0 Δz 0..gridNode1D 0 Δz 1,
        ∫ y in gridNode1D 0 Δz 0..gridNode1D 0 Δz 1,
          q1CellInterp2D B_x 0 0 0 0 Δz Δz z y) = 3 / 64 ∧
      weakStiff2D m 0 0 Δz (extNodal2D u_int) p₀ = (q1Stiffness2D m Δz *ᵥ u_int) p₀ ∧
      weakMass2D m 0 0 Δz (extNodal2D u_int) p₀ = (q1Mass2D m Δz *ᵥ u_int) p₀ ∧
      ((u_z * weakConvY2D m 0 0 Δz B_x p₀ : ℝ) : ℂ) =
        ((u_z * Δz / 12 : ℝ) : ℂ) * stencilApply2D q1Stencil2D (liftNat2D B_x) 1 1 ∧
      ((u_z * weakAvgIBPY2D m 0 0 Δz B_x p₀ : ℝ) : ℂ) =
        ((u_z * Δz / 8 : ℝ) : ℂ) * stencilApply2D r1Stencil2D (liftNat2D B_x) 1 1 ∧
      u_z * weakConvY2D m 0 0 Δz B_x p₀ = 2 / 3 ∧
      u_z * weakAvgIBPY2D m 0 0 Δz B_x p₀ = 3 / 4 ∧
      ((μ * σ * u_z * weakMass2D m 0 0 Δz B_x p₀ : ℝ) : ℂ) =
        ((pecletNumber μ σ u_z Δz * Δz / 18 : ℝ) : ℂ) *
          stencilApply2D m1Stencil2D (liftNat2D B_x) 1 1 ∧
      ((μ * σ * u_z * weakAvgMass2D m 0 0 Δz B_x p₀ : ℝ) : ℂ) =
        ((pecletNumber μ σ u_z Δz * Δz / 8 : ℝ) : ℂ) *
          stencilApply2D n1Stencil2D (liftNat2D B_x) 1 1 ∧
      μ * σ * u_z * weakMass2D m 0 0 Δz B_x p₀ = 8 / 3 ∧
      μ * σ * u_z * weakAvgMass2D m 0 0 Δz B_x p₀ = 3 := by
  intro m Δz μ σ u_z B_x u_int p₀
  have hΔz : Δz ≠ 0 := by norm_num
  have hPe : pecletNumber μ σ u_z Δz = 2 := by rw [pecletNumber_def]; norm_num [μ, σ, u_z, Δz]
  have hflux := fluxConservation_q1Cell2D B_x 0 0 0 0 hΔz hΔz
  have hmat := weakStiff2D_and_weakMass2D_eq_matrix m 0 hΔz u_int p₀
  have hPhiG := (weakForm2DPhi_galerkin_eq m 0 0 hΔz u_z B_x B_x B_x B_x p₀).2
  have hPhiP := weakForm2DPhi_proposed_eq m 0 0 hΔz u_z B_x p₀
  have hAyG := (weakForm2DAy_galerkin_eq m 0 0 hΔz μ σ u_z (by norm_num) B_x B_x B_x B_x p₀).2
  have hAyP := weakForm2DAy_proposed_eq m 0 0 hΔz μ σ u_z B_x p₀
  refine ⟨hPe, ?_, hmat.1, hmat.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hflux, elementalAvg2D_apply]; norm_num [B_x, Δz]
  · rw [hPhiG, Complex.ofReal_mul, ← stencilApply2D_q1_liftNat2D]; rfl
  · rw [hPhiP, Complex.ofReal_mul, ← stencilApply2D_r1_liftNat2D]; rfl
  · rw [hPhiG, stencilQ1Real_def]; norm_num [B_x, u_z, Δz]
  · rw [hPhiP, stencilR1Real_def]; norm_num [B_x, u_z, Δz]
  · rw [hAyG, Complex.ofReal_mul, ← stencilApply2D_m1_liftNat2D]; rfl
  · rw [hAyP, Complex.ofReal_mul, ← stencilApply2D_n1_liftNat2D]; rfl
  · rw [hAyG, hPe, stencilM1Real_def]; norm_num [B_x, Δz]
  · rw [hAyP, hPe, stencilN1Real_def]; norm_num [B_x, Δz]

end ConcreteWitness2D

end Papers.arxiv_1608_01185
