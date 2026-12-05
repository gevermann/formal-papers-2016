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

/-!
# Appendix: 1D and 2D Bilateral Z-Transform Transfer Functions and Stability

Formalization of Appendix 4.1 (Eqs. (40)–(45)) of Subramanian–Kumar
(`arXiv:1608.01185v2`, lines 424–454), built directly over `PaperLib.Analysis.ZTransform`:

1. **1D Z-transform, shifting, and rational transfer functions (Eqs. (40)–(42), lines 428–440)**:
   `Papers.arxiv_1608_01185.rationalTransfer1D`, multi-pole causal geometric combinations
   `Papers.arxiv_1608_01185.causalModeSum1D`, open unit-disk asymptotic stability (`‖a_t‖ < 1`),
   unit-circle marginal stability (`‖a₀‖ = 1`), and sustained oscillation / non-summability when
   a simple pole lies at `-1`.
2. **2D separable Z-transform and unit-bidisk stability (Eqs. (43)–(45), lines 442–454)**:
   repaired separable 2D rational transfer function `Papers.arxiv_1608_01185.separableTransfer2D`
   (using `(zₘ - a_tm)` in the second denominator product and formulated without requiring the
   causality degree bounds `Sn ≤ Tn, Sm ≤ Tm`), multi-mode 2D causal combinations
   `Papers.arxiv_1608_01185.causalModeSum2D`, open unit-bidisk decay, bicircle marginal stability,
   and slice oscillation at `-1`.
3. **Compiling counterexample for Eq. (45) and separable filter witnesses**:
   exact 2D difference-equation witness `U = causalGeom2D (1/2) (1/2)` and explicit refutation of
   the misprinted literal RHS `Papers.arxiv_1608_01185.literalHztf2D` at `(1, 2)`.

## Main declarations

* `Papers.arxiv_1608_01185.rationalTransfer1D`, `Papers.arxiv_1608_01185.causalModeSum1D`,
  `Papers.arxiv_1608_01185.zTransform1DSummable_causalModeSum1D`,
  `Papers.arxiv_1608_01185.zTransform1D_causalModeSum1D`,
  `Papers.arxiv_1608_01185.tendsto_causalModeSum1D_atTop_nhds_zero`,
  `norm_causalGeom1D_unit_circle`,
  `Papers.arxiv_1608_01185.not_tendsto_causalModeSum1D_neg_one`,
  `Papers.arxiv_1608_01185.not_zTransform1DSummable_causalModeSum1D_neg_one`.
* `Papers.arxiv_1608_01185.separableTransfer2D`,
  `Papers.arxiv_1608_01185.separableTransfer2D_eq`,
  `Papers.arxiv_1608_01185.literalHztf2D`, `Papers.arxiv_1608_01185.causalModeSum2D`,
  `Papers.arxiv_1608_01185.zTransform2DSummable_causalModeSum2D`,
  `Papers.arxiv_1608_01185.zTransform2D_causalModeSum2D`,
  `Papers.arxiv_1608_01185.tendsto_causalModeSum2D_cofinite_nhds_zero`,
  `norm_causalGeom2D_unit_bicircle`.
* `Papers.arxiv_1608_01185.appendix_filter1D_witness`,
  `Papers.arxiv_1608_01185.appendix_filter2D_witness`,
  `Papers.arxiv_1608_01185.not_literalHztf2D_eq_separableTransfer_witness`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 4.1 (lines 424–454):
* 1D Z-transform definition and shift laws (Eqs. (40)–(41), lines 428–435): bridged to
  `Complex.zTransform1D`, `Complex.zTransform1D_shift_add`, `Complex.zTransform1D_shift_sub`.
* Eq. (42) (lines 437–440): `Papers.arxiv_1608_01185.rationalTransfer1D`,
  `Papers.arxiv_1608_01185.tendsto_causalModeSum1D_atTop_nhds_zero`,
  `Papers.arxiv_1608_01185.not_tendsto_causalModeSum1D_neg_one`.
* 2D Z-transform definition and shift laws (Eqs. (43)–(44), lines 442–449): bridged to
  `Complex.zTransform2D`, `Complex.zTransform2D_shift_add`, `Complex.zTransform2D_shift_sub`.
* Eq. (45) (lines 451–454): `Papers.arxiv_1608_01185.separableTransfer2D`,
  `Papers.arxiv_1608_01185.tendsto_causalModeSum2D_cofinite_nhds_zero`,
  `Papers.arxiv_1608_01185.not_literalHztf2D_eq_separableTransfer_witness`.

## Formalization notes

* Line 452 (Eq. (45), `arXiv:1608.01185v2`): the second denominator product is printed as
  `\prod_{tm=1}^{Tm} (Z_n - a_{tm})` with `Z_n` instead of `Z_m`. Replacing `(Z_n - a_{tm})`
  with `(Z_m - a_{tm})` yields `Papers.arxiv_1608_01185.separableTransfer2D`, whereas the literal
  expression `Papers.arxiv_1608_01185.literalHztf2D` differs from the true separable 2D transfer
  function (`Papers.arxiv_1608_01185.not_literalHztf2D_eq_separableTransfer_witness`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Complex Filter Topology

/-! ### 1. 1D Rational Transfer Functions and Unit-Disk Stability -/

section Appendix1D

/-- 1D rational Z-domain transfer function
`b₀ * (∏ s : Fin S, (z - bRoots s)) / (∏ t : Fin T, (z - aRoots t))`. -/
noncomputable def rationalTransfer1D (b₀ : ℂ) {S T : ℕ} (bRoots : Fin S → ℂ)
    (aRoots : Fin T → ℂ) (z : ℂ) : ℂ :=
  b₀ * (∏ s : Fin S, (z - bRoots s)) / (∏ t : Fin T, (z - aRoots t))

theorem rationalTransfer1D_def (b₀ : ℂ) {S T : ℕ} (bRoots : Fin S → ℂ)
    (aRoots : Fin T → ℂ) (z : ℂ) :
    rationalTransfer1D b₀ bRoots aRoots z =
      b₀ * (∏ s : Fin S, (z - bRoots s)) / (∏ t : Fin T, (z - aRoots t)) := rfl

@[simp, grind =]
theorem rationalTransfer1D_apply (b₀ : ℂ) {S T : ℕ} (bRoots : Fin S → ℂ)
    (aRoots : Fin T → ℂ) (z : ℂ) :
    rationalTransfer1D b₀ bRoots aRoots z =
      b₀ * (∏ s : Fin S, (z - bRoots s)) / (∏ t : Fin T, (z - aRoots t)) := rfl

/-- Rational transfer formula for any finite-stencil 1D difference equation `S_a U = S_b V` whose
stencils factor into Laurent monomials times root products `b₀ * ∏ (z - b_s)` and `∏ (z - a_t)`. -/
theorem zTransform1D_div_eq_rationalTransfer1D {a b : ℤ →₀ ℂ} {U V : ℤ → ℂ} {z : ℂ}
    (b₀ : ℂ) {S T : ℕ} (bRoots : Fin S → ℂ) (aRoots : Fin T → ℂ) (k₁ : ℤ)
    (hab : stencilApply1D a U = stencilApply1D b V)
    (ha_sym : ∑ k ∈ a.support, a k * z ^ k = z ^ k₁ * ∏ t : Fin T, (z - aRoots t))
    (hb_sym : ∑ k ∈ b.support, b k * z ^ k = z ^ k₁ * b₀ * ∏ s : Fin S, (z - bRoots s))
    (hz : z ≠ 0) (hU : zTransform1DSummable U z) (hV : zTransform1DSummable V z)
    (hVz : zTransform1D V z ≠ 0) (hpoles : ∀ t : Fin T, z ≠ aRoots t) :
    zTransform1D U z / zTransform1D V z = rationalTransfer1D b₀ bRoots aRoots z := by
  have hprod_ne : (∏ t : Fin T, (z - aRoots t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hpoles t)
  have ha_ne : ∑ k ∈ a.support, a k * z ^ k ≠ 0 := by
    rw [ha_sym]; exact mul_ne_zero (zpow_ne_zero k₁ hz) hprod_ne
  rw [zTransform1D_div_eq_of_stencilApply1D_eq hab hz hU hV hVz ha_ne, ha_sym, hb_sym,
    rationalTransfer1D_def]
  have hzpow : z ^ k₁ ≠ 0 := zpow_ne_zero k₁ hz
  field_simp [hzpow, hprod_ne]

/-- Superposition of finitely many causal geometric pole modes `∑ t, w t * causalGeom1D (a t)`. -/
def causalModeSum1D {T : ℕ} (w a : Fin T → ℂ) (n : ℤ) : ℂ :=
  ∑ t : Fin T, w t * causalGeom1D (a t) n

theorem causalModeSum1D_def {T : ℕ} (w a : Fin T → ℂ) (n : ℤ) :
    causalModeSum1D w a n = ∑ t : Fin T, w t * causalGeom1D (a t) n := rfl

@[simp, grind =]
theorem causalModeSum1D_apply {T : ℕ} (w a : Fin T → ℂ) (n : ℤ) :
    causalModeSum1D w a n = ∑ t : Fin T, w t * causalGeom1D (a t) n := rfl

/-- If every pole satisfies `‖a t‖ < ‖z‖`, then `causalModeSum1D w a` is 1D Z-transform summable
at `z`. -/
theorem zTransform1DSummable_causalModeSum1D {T : ℕ} (w a : Fin T → ℂ) {z : ℂ}
    (ha : ∀ t : Fin T, ‖a t‖ < ‖z‖) :
    zTransform1DSummable (causalModeSum1D w a) z := by
  rw [show causalModeSum1D w a = fun n ↦ ∑ t : Fin T, (fun m ↦ w t * causalGeom1D (a t) m) n
    from rfl]
  exact zTransform1DSummable_finset_sum fun t _ ↦
    (zTransform1DSummable_causalGeom1D (ha t)).const_mul (w t)

/-- Closed-form Z-transform of a causal multi-pole superposition when `∀ t, ‖a t‖ < ‖z‖`. -/
theorem zTransform1D_causalModeSum1D {T : ℕ} (w a : Fin T → ℂ) {z : ℂ}
    (ha : ∀ t : Fin T, ‖a t‖ < ‖z‖) :
    zTransform1D (causalModeSum1D w a) z = ∑ t : Fin T, w t * (z / (z - a t)) := by
  rw [show causalModeSum1D w a = fun n ↦ ∑ t : Fin T, (fun m ↦ w t * causalGeom1D (a t) m) n
    from rfl, zTransform1D_finset_sum fun t _ ↦
      (zTransform1DSummable_causalGeom1D (ha t)).const_mul (w t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [zTransform1D_const_mul, zTransform1D_causalGeom1D (ha t)]

/-- **Open unit-disk asymptotic stability**: if every pole `a t` lies strictly inside the unit
circle (`‖a t‖ < 1`), then `causalModeSum1D w a n → 0` as `n → ∞`. -/
theorem tendsto_causalModeSum1D_atTop_nhds_zero {T : ℕ} (w a : Fin T → ℂ)
    (ha : ∀ t : Fin T, ‖a t‖ < 1) :
    Tendsto (fun n : ℕ ↦ causalModeSum1D w a n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ∑ t : Fin T, w t * causalGeom1D (a t) n) atTop
      (𝓝 (∑ _t : Fin T, (0 : ℂ))) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ by
      simpa only [mul_zero] using (tendsto_causalGeom1D_atTop_nhds_zero (ha t)).const_mul (w t)
  simpa using hlim

/-- **Unit-circle marginal amplitude preservation**: a pole on the circumference `‖a₀‖ = 1` keeps
constant modulus `1` for all `n : ℕ`. -/
theorem norm_causalGeom1D_unit_circle {a₀ : ℂ} (ha₀ : ‖a₀‖ = 1) (n : ℕ) :
    ‖causalGeom1D a₀ n‖ = 1 := by
  simp [causalGeom1D_natCast, ha₀]

/-- **Sustained oscillation from a `-1` pole**: if `a t₀ = -1` with `w t₀ ≠ 0` and all other poles
lie strictly inside the unit circle (`‖a t‖ < 1` for `t ≠ t₀`), then `causalModeSum1D w a` fails
to converge to any limit `c : ℂ` (in particular not to `0`). -/
theorem not_tendsto_causalModeSum1D_neg_one {T : ℕ} (w a : Fin T → ℂ) (t₀ : Fin T)
    (ht₀ : a t₀ = -1) (hw₀ : w t₀ ≠ 0) (hother : ∀ t : Fin T, t ≠ t₀ → ‖a t‖ < 1) (c : ℂ) :
    ¬ Tendsto (fun n : ℕ ↦ causalModeSum1D w a n) atTop (𝓝 c) := by
  intro hlim
  let rest : ℕ → ℂ := fun n ↦ ∑ t ∈ Finset.univ.erase t₀, w t * causalGeom1D (a t) n
  have hrest : Tendsto rest atTop (𝓝 0) := by
    have hsum : Tendsto rest atTop (𝓝 (∑ _t ∈ Finset.univ.erase t₀, (0 : ℂ))) :=
      tendsto_finsetSum (Finset.univ.erase t₀) fun t ht ↦ by
        have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
        simpa only [mul_zero] using
          (tendsto_causalGeom1D_atTop_nhds_zero (hother t hne)).const_mul (w t)
    simpa using hsum
  have hterm : Tendsto (fun n : ℕ ↦ w t₀ * causalGeom1D (-1) n) atTop (𝓝 c) := by
    have hsub := hlim.sub hrest
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hsplit := Finset.add_sum_erase Finset.univ (fun t ↦ w t * causalGeom1D (a t) n)
      (Finset.mem_univ t₀)
    dsimp [rest]
    rw [← hsplit, ht₀]
    ring
  have h1d : Tendsto (fun n : ℕ ↦ causalGeom1D (-1) n) atTop (𝓝 ((w t₀)⁻¹ * c)) := by
    simpa [hw₀] using hterm.const_mul (w t₀)⁻¹
  exact not_tendsto_causalGeom1D_neg_one ((w t₀)⁻¹ * c) h1d

/-- If `a t₀ = -1`, `w t₀ ≠ 0`, and all other poles satisfy `‖a t‖ < ‖z‖`, then
`causalModeSum1D w a` fails to be 1D Z-transform summable at any nonzero `z` with `‖z‖ ≤ 1`. -/
theorem not_zTransform1DSummable_causalModeSum1D_neg_one {T : ℕ} (w a : Fin T → ℂ) (t₀ : Fin T)
    (ht₀ : a t₀ = -1) (hw₀ : w t₀ ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz_le : ‖z‖ ≤ 1)
    (hother : ∀ t : Fin T, t ≠ t₀ → ‖a t‖ < ‖z‖) :
    ¬ zTransform1DSummable (causalModeSum1D w a) z := by
  intro hsum
  have hrest : zTransform1DSummable
      (fun n ↦ ∑ t ∈ Finset.univ.erase t₀, w t * causalGeom1D (a t) n) z :=
    zTransform1DSummable_finset_sum fun t ht ↦
      (zTransform1DSummable_causalGeom1D (hother t (Finset.mem_erase.mp ht).1)).const_mul (w t)
  have hdiff := hsum.sub hrest
  have hsingle : zTransform1DSummable (causalGeom1D (-1)) z := by
    have hcon : zTransform1DSummable (fun n ↦ w t₀ * causalGeom1D (-1) n) z := by
      refine (zTransform1DSummable_congr fun n ↦ ?_).mp hdiff
      have hsplit := Finset.add_sum_erase Finset.univ (fun t ↦ w t * causalGeom1D (a t) n)
        (Finset.mem_univ t₀)
      change causalModeSum1D w a n - ∑ t ∈ Finset.univ.erase t₀, w t * causalGeom1D (a t) n = _
      rw [causalModeSum1D_apply, ← hsplit, ht₀]
      ring
    simpa [hw₀] using hcon.const_mul (w t₀)⁻¹
  exact not_zTransform1DSummable_causalGeom1D_neg_one hz hz_le hsingle

end Appendix1D

/-! ### 2. Separable 2D Rational Transfer Functions and Unit-Bidisk Stability -/

section Appendix2D

/-- Repaired separable 2D rational Z-domain transfer function: uses `(zₘ - aRootsM tm)` in the
second denominator product so both coordinate factors separate cleanly. -/
noncomputable def separableTransfer2D (b₀n b₀m : ℂ) {Sn Sm Tn Tm : ℕ}
    (bRootsN : Fin Sn → ℂ) (bRootsM : Fin Sm → ℂ)
    (aRootsN : Fin Tn → ℂ) (aRootsM : Fin Tm → ℂ) (zₙ zₘ : ℂ) : ℂ :=
  rationalTransfer1D b₀n bRootsN aRootsN zₙ * rationalTransfer1D b₀m bRootsM aRootsM zₘ

theorem separableTransfer2D_def (b₀n b₀m : ℂ) {Sn Sm Tn Tm : ℕ}
    (bRootsN : Fin Sn → ℂ) (bRootsM : Fin Sm → ℂ)
    (aRootsN : Fin Tn → ℂ) (aRootsM : Fin Tm → ℂ) (zₙ zₘ : ℂ) :
    separableTransfer2D b₀n b₀m bRootsN bRootsM aRootsN aRootsM zₙ zₘ =
      rationalTransfer1D b₀n bRootsN aRootsN zₙ * rationalTransfer1D b₀m bRootsM aRootsM zₘ := rfl

/-- Combined numerator/denominator product expression of `separableTransfer2D`. -/
theorem separableTransfer2D_eq (b₀n b₀m : ℂ) {Sn Sm Tn Tm : ℕ}
    (bRootsN : Fin Sn → ℂ) (bRootsM : Fin Sm → ℂ)
    (aRootsN : Fin Tn → ℂ) (aRootsM : Fin Tm → ℂ) (zₙ zₘ : ℂ) :
    separableTransfer2D b₀n b₀m bRootsN bRootsM aRootsN aRootsM zₙ zₘ =
      (b₀n * b₀m) * ((∏ sn : Fin Sn, (zₙ - bRootsN sn)) * (∏ sm : Fin Sm, (zₘ - bRootsM sm))) /
        ((∏ tn : Fin Tn, (zₙ - aRootsN tn)) * (∏ tm : Fin Tm, (zₘ - aRootsM tm))) := by
  rw [separableTransfer2D_def, rationalTransfer1D_def, rationalTransfer1D_def, div_mul_div_comm]
  ring

/-- Literal misprinted separable 2D transfer formula where the second denominator product uses
`(zₙ - aRootsM tm)` rather than `(zₘ - aRootsM tm)`. -/
noncomputable def literalHztf2D (b₀n b₀m : ℂ) {Sn Sm Tn Tm : ℕ}
    (bRootsN : Fin Sn → ℂ) (bRootsM : Fin Sm → ℂ)
    (aRootsN : Fin Tn → ℂ) (aRootsM : Fin Tm → ℂ) (zₙ zₘ : ℂ) : ℂ :=
  (b₀n * b₀m) * ((∏ sn : Fin Sn, (zₙ - bRootsN sn)) * (∏ sm : Fin Sm, (zₘ - bRootsM sm))) /
    ((∏ tn : Fin Tn, (zₙ - aRootsN tn)) * (∏ tm : Fin Tm, (zₙ - aRootsM tm)))

theorem literalHztf2D_def (b₀n b₀m : ℂ) {Sn Sm Tn Tm : ℕ}
    (bRootsN : Fin Sn → ℂ) (bRootsM : Fin Sm → ℂ)
    (aRootsN : Fin Tn → ℂ) (aRootsM : Fin Tm → ℂ) (zₙ zₘ : ℂ) :
    literalHztf2D b₀n b₀m bRootsN bRootsM aRootsN aRootsM zₙ zₘ =
      (b₀n * b₀m) * ((∏ sn : Fin Sn, (zₙ - bRootsN sn)) * (∏ sm : Fin Sm, (zₘ - bRootsM sm))) /
        ((∏ tn : Fin Tn, (zₙ - aRootsN tn)) * (∏ tm : Fin Tm, (zₙ - aRootsM tm))) := rfl

/-- Superposition of finitely many separable 2D causal geometric modes. -/
def causalModeSum2D {T : ℕ} (w a b : Fin T → ℂ) (m n : ℤ) : ℂ :=
  ∑ t : Fin T, w t * causalGeom2D (a t) (b t) m n

theorem causalModeSum2D_def {T : ℕ} (w a b : Fin T → ℂ) (m n : ℤ) :
    causalModeSum2D w a b m n = ∑ t : Fin T, w t * causalGeom2D (a t) (b t) m n := rfl

@[simp, grind =]
theorem causalModeSum2D_apply {T : ℕ} (w a b : Fin T → ℂ) (m n : ℤ) :
    causalModeSum2D w a b m n = ∑ t : Fin T, w t * causalGeom2D (a t) (b t) m n := rfl

/-- If every pole pair satisfies `‖a t‖ < ‖zₙ‖` and `‖b t‖ < ‖zₘ‖`, then `causalModeSum2D w a b`
is 2D Z-transform summable at `(zₙ, zₘ)`. -/
theorem zTransform2DSummable_causalModeSum2D {T : ℕ} (w a b : Fin T → ℂ) {zₙ zₘ : ℂ}
    (ha : ∀ t : Fin T, ‖a t‖ < ‖zₙ‖) (hb : ∀ t : Fin T, ‖b t‖ < ‖zₘ‖) :
    zTransform2DSummable (causalModeSum2D w a b) zₙ zₘ := by
  rw [show causalModeSum2D w a b =
      fun m n ↦ ∑ t : Fin T, (fun i j ↦ w t * causalGeom2D (a t) (b t) i j) m n from rfl]
  exact zTransform2DSummable_finset_sum fun t _ ↦
    (zTransform2DSummable_causalGeom2D (ha t) (hb t)).const_mul (w t)

/-- Closed-form 2D Z-transform of `causalModeSum2D w a b` whenever `‖a t‖ < ‖zₙ‖` and
`‖b t‖ < ‖zₘ‖` for all `t`. -/
theorem zTransform2D_causalModeSum2D {T : ℕ} (w a b : Fin T → ℂ) {zₙ zₘ : ℂ}
    (ha : ∀ t : Fin T, ‖a t‖ < ‖zₙ‖) (hb : ∀ t : Fin T, ‖b t‖ < ‖zₘ‖) :
    zTransform2D (causalModeSum2D w a b) zₙ zₘ =
      ∑ t : Fin T, w t * ((zₙ / (zₙ - a t)) * (zₘ / (zₘ - b t))) := by
  rw [show causalModeSum2D w a b =
      fun m n ↦ ∑ t : Fin T, (fun i j ↦ w t * causalGeom2D (a t) (b t) i j) m n from rfl,
    zTransform2D_finset_sum fun t _ ↦
      (zTransform2DSummable_causalGeom2D (ha t) (hb t)).const_mul (w t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [zTransform2D_const_mul, zTransform2D_causalGeom2D (ha t) (hb t)]

/-- **Open unit-bidisk asymptotic stability**: if `‖a t‖ < 1` and `‖b t‖ < 1` for every mode `t`,
then `causalModeSum2D w a b p.1 p.2 → 0` along `cofinite` on `ℕ × ℕ`. -/
theorem tendsto_causalModeSum2D_cofinite_nhds_zero {T : ℕ} (w a b : Fin T → ℂ)
    (ha : ∀ t : Fin T, ‖a t‖ < 1) (hb : ∀ t : Fin T, ‖b t‖ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦ causalModeSum2D w a b p.1 p.2) cofinite (𝓝 0) := by
  have hlim : Tendsto
      (fun p : ℕ × ℕ ↦ ∑ t : Fin T, w t * causalGeom2D (a t) (b t) p.1 p.2) cofinite
      (𝓝 (∑ _t : Fin T, (0 : ℂ))) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ by
      simpa only [mul_zero] using
        (tendsto_causalGeom2D_cofinite_nhds_zero (ha t) (hb t)).const_mul (w t)
  simpa using hlim

/-- **Unit-bicircle marginal stability**: if `‖a₀‖ = 1` and `‖b₀‖ = 1`, then
`‖causalGeom2D a₀ b₀ m n‖ = 1` for all `m, n : ℕ`. -/
theorem norm_causalGeom2D_unit_bicircle {a₀ b₀ : ℂ} (ha₀ : ‖a₀‖ = 1) (hb₀ : ‖b₀‖ = 1)
    (m n : ℕ) : ‖causalGeom2D a₀ b₀ m n‖ = 1 := by
  simp [causalGeom2D_natCast, ha₀, hb₀]

end Appendix2D

/-! ### 3. Concrete Filter Witnesses and Misprinted Transfer Counterexample -/

section Witnesses

/-- Concrete 1D stable causal filter witness (`S = 1 ≤ T = 1`, pole `a = 1 / 2` inside unit disk):
`U = causalGeom1D (1 / 2)` and `V = Pi.single 0 1` satisfy the difference equation with
`zTransform1D U z / zTransform1D V z = rationalTransfer1D 1 ![0] ![1 / 2] z` for all `1 / 2 < ‖z‖`,
and `U n → 0` as `n → ∞`. -/
theorem appendix_filter1D_witness {z : ℂ} (hz : (1 / 2 : ℝ) < ‖z‖) :
    let c : ℤ →₀ ℂ := Finsupp.single 0 1 - Finsupp.single (-1) (1 / 2)
    stencilApply1D c (causalGeom1D (1 / 2)) = Pi.single 0 1 ∧
      zTransform1DSummable (causalGeom1D (1 / 2)) z ∧
      zTransform1D (causalGeom1D (1 / 2)) z / zTransform1D (Pi.single (0 : ℤ) (1 : ℂ)) z =
        rationalTransfer1D 1 ![0] ![1 / 2] z ∧
      Tendsto (fun n : ℕ ↦ causalGeom1D (1 / 2) n) atTop (𝓝 0) := by
  intro c
  have ha : ‖(1 / 2 : ℂ)‖ < ‖z‖ := by simpa using hz
  refine ⟨causalGeom1D_half_difference_witness, zTransform1DSummable_causalGeom1D ha, ?_,
    tendsto_causalGeom1D_atTop_nhds_zero (by norm_num)⟩
  rw [zTransform1D_causalGeom1D ha, zTransform1D_single, neg_zero, zpow_zero, mul_one, div_one,
    rationalTransfer1D_def]
  simp

/-- Concrete 2D separable stable causal filter witness (`Sn = 1 ≤ Tn = 1`, `Sm = 1 ≤ Tm = 1`,
poles `(1 / 2, 1 / 2)` inside the open unit bidisk): for `1 / 2 < ‖zₙ‖` and `1 / 2 < ‖zₘ‖`,
the 2D Z-transform ratio agrees identically with `separableTransfer2D` and `U → 0` cofinally. -/
theorem appendix_filter2D_witness {zₙ zₘ : ℂ}
    (hzₙ : (1 / 2 : ℝ) < ‖zₙ‖) (hzₘ : (1 / 2 : ℝ) < ‖zₘ‖) :
    let c1 : ℤ →₀ ℂ := Finsupp.single 0 1 - Finsupp.single (-1) (1 / 2)
    let U : ℤ → ℤ → ℂ := causalGeom2D (1 / 2) (1 / 2)
    let V : ℤ → ℤ → ℂ := fun m n ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (m, n)
    stencilApply2D (outerStencil2D c1 c1) U = V ∧
      zTransform2DSummable U zₙ zₘ ∧
      zTransform2D U zₙ zₘ / zTransform2D V zₙ zₘ =
        separableTransfer2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] zₙ zₘ ∧
      Tendsto (fun p : ℕ × ℕ ↦ U p.1 p.2) cofinite (𝓝 0) := by
  intro c1 U V
  have ha : ‖(1 / 2 : ℂ)‖ < ‖zₙ‖ := by simpa using hzₙ
  have hb : ‖(1 / 2 : ℂ)‖ < ‖zₘ‖ := by simpa using hzₘ
  refine ⟨causalGeom2D_half_difference_witness, zTransform2DSummable_causalGeom2D ha hb, ?_,
    tendsto_causalGeom2D_cofinite_nhds_zero (by norm_num) (by norm_num)⟩
  have hV : zTransform2D V zₙ zₘ = 1 := by
    dsimp only [V]
    rw [zTransform2D_single]
    simp
  rw [zTransform2D_causalGeom2D ha hb, hV, div_one, separableTransfer2D_def,
    rationalTransfer1D_def, rationalTransfer1D_def]
  simp

/-- **Compiling counterexample for the misprinted separable 2D transfer formula**:
on the genuine separable causal filter `U = causalGeom2D (1 / 2) (1 / 2)`, `V = δ_{(0, 0)}`
(`Sn = Sm = 1 ≤ Tn = Tm = 1`), the true 2D transfer ratio at `(zₙ, zₘ) = (1, 2)` equals `8 / 3`,
matching `separableTransfer2D` (using `zₘ - aRootsM tm`), whereas `literalHztf2D` (using
`zₙ - aRootsM tm`) evaluates to `8 ≠ 8 / 3`. -/
theorem not_literalHztf2D_eq_separableTransfer_witness :
    let c1 : ℤ →₀ ℂ := Finsupp.single 0 1 - Finsupp.single (-1) (1 / 2)
    let U : ℤ → ℤ → ℂ := causalGeom2D (1 / 2) (1 / 2)
    let V : ℤ → ℤ → ℂ := fun m n ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (m, n)
    stencilApply2D (outerStencil2D c1 c1) U = V ∧
      zTransform2DSummable U 1 2 ∧
      zTransform2D U 1 2 / zTransform2D V 1 2 = (8 / 3 : ℂ) ∧
      separableTransfer2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] 1 2 = (8 / 3 : ℂ) ∧
      literalHztf2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] 1 2 = (8 : ℂ) ∧
      literalHztf2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] 1 2 ≠
        zTransform2D U 1 2 / zTransform2D V 1 2 := by
  intro c1 U V
  have hw := appendix_filter2D_witness (zₙ := (1 : ℂ)) (zₘ := (2 : ℂ)) (by norm_num) (by norm_num)
  have hsep : separableTransfer2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] 1 2 = (8 / 3 : ℂ) := by
    rw [separableTransfer2D_eq]
    simp_rw [Fin.prod_univ_one, Matrix.cons_val_zero]
    norm_num
  have hlit : literalHztf2D 1 1 ![0] ![0] ![1 / 2] ![1 / 2] 1 2 = (8 : ℂ) := by
    rw [literalHztf2D_def]
    simp_rw [Fin.prod_univ_one, Matrix.cons_val_zero]
    norm_num
  have hratio : zTransform2D U 1 2 / zTransform2D V 1 2 = (8 / 3 : ℂ) :=
    hw.2.2.1.trans hsep
  refine ⟨hw.1, hw.2.1, hratio, hsep, hlit, ?_⟩
  rw [hratio, hlit]
  norm_num

end Witnesses

end Papers.arxiv_1608_01185
