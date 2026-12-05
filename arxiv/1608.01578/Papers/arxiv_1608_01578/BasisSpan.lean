module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_1608_01578.AlgebraicStructure

/-!
# Countable Generating Set and Spanning of `𝓓_μ ∪ 𝓝_μ` for `Σ_μ`

This module formalizes the first half of Section 2 of Kuize Zhang, "Basis for the linear space of
matrices under equivalence" (`arXiv:1608.01578v1`):
- Proposition 14: the countable family `{⟨E^{kp × kq}_{ij}⟩ | k ≥ 1}` (Equation (16))
  spans `(Σ_μ, ∔)`, every tail `k ≥ l` spans `(Σ_μ, ∔)` (lines 467–476), and `(Σ_μ, ∔)`
  has infinite dimension.
- The candidate basis family `𝓓_μ ∪ 𝓝_μ` (Equations (18)–(19)), irreducibility of each
  generator `E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}` (Footnote 1), and part (i) of Theorem 15:
  `𝓓_μ ∪ 𝓝_μ` spans `(Σ_μ, ∔)` via greedy greatest-common-divisor telescoping
  (Equations (22) and (25)).

## Main declarations

* `Papers.arxiv_1608_01578.stdUnitElem`: equivalence class `⟨E^{kp × kq}_{ij}⟩ ∈ Σ_μ`.
* `Papers.arxiv_1608_01578.span_stdUnitElem_eq_top`: `{⟨E^{kp × kq}_{ij}⟩ | k ≥ 1}` spans `Σ_μ`.
* `Papers.arxiv_1608_01578.stdUnitElem_tail_span`: every tail `k ≥ l` spans `Σ_μ`.
* `Papers.arxiv_1608_01578.not_finiteDimensional_quotientSigma`: `Σ_μ` is infinite-dimensional.
* `Papers.arxiv_1608_01578.BasisIndex`: index type for `𝓓_μ ∪ 𝓝_μ` (Equation (19)).
* `Papers.arxiv_1608_01578.isIrreducible_basisRatioMat`: each basis generator is irreducible.
* `Papers.arxiv_1608_01578.span_basisElem_eq_top`: `𝓓_μ ∪ 𝓝_μ` spans `Σ_μ` (Theorem 15(i)).

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 2
(Proposition 14, Equations (16)–(17), lines 467–476, Theorem 15,
Equations (18)–(19), Footnote 1, Equations (22) and (25)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section GeneratingSet

/-- Standard matrix unit `E^{kp × kq}_{ij}` as an element of `𝓜_μ` when `p / q = μ` and `k ≥ 1`. -/
def stdRatioUnit {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hrat : (p : ℚ) / (q : ℚ) = μ)
    {k : ℕ} (_hk : 0 < k) (i : Fin (k * p)) (j : Fin (k * q)) : RatioMatrix μ where
  rows := k * p
  cols := k * q
  rows_pos := Nat.mul_pos _hk hp
  cols_pos := Nat.mul_pos _hk hq
  ratio_eq := by
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt _hk)
    push_cast
    rw [mul_div_mul_left _ _ hk', hrat]
  val := Matrix.single i j 1

/-- Equivalence class `⟨E^{kp × kq}_{ij}⟩ ∈ Σ_μ`. -/
noncomputable def stdUnitElem {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) {k : ℕ} (hk : 0 < k) (i : Fin (k * p)) (j : Fin (k * q)) :
    QuotientSigma μ :=
  QuotientSigma.mk (stdRatioUnit hp hq hrat hk i j)

/-- Index type for the countable generating family (Equation (16)). -/
abbrev StdUnitIndex (p q : ℕ) : Type :=
  Σ k : {k : ℕ // 0 < k}, Fin (k.1 * p) × Fin (k.1 * q)

/-- Every matrix `A ∈ 𝓜_μ` with `μ = p / q` (`Nat.Coprime p q`) has dimensions `(k * p, k * q)`
for some `k ≥ 1`. -/
theorem exists_mul_dim_of_coprime {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) (A : RatioMatrix μ) :
    ∃ (k : ℕ) (_hk : 0 < k), A.rows = k * p ∧ A.cols = k * q := by
  have hmul : A.rows * q = p * A.cols := by
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hAc : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
    have h2 : (A.rows : ℚ) / (A.cols : ℚ) = (p : ℚ) / (q : ℚ) := A.ratio_eq.trans hrat.symm
    rw [div_eq_div_iff hAc hq'] at h2
    exact_mod_cast h2
  have hp_dvd : p ∣ A.rows := hcop.dvd_of_dvd_mul_right ⟨A.cols, by linarith⟩
  obtain ⟨k, hk_eq⟩ := hp_dvd
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk_eq
    have := A.rows_pos
    omega
  have hq_eq : A.cols = k * q := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p * A.cols = A.rows * q := hmul.symm
      _ = (p * k) * q := by rw [hk_eq]
      _ = p * (k * q) := by ring
  exact ⟨k, hk_pos, by linarith, hq_eq⟩

private theorem mk_eq_of_kronOne_submatrix {μ : ℚ} (A B : RatioMatrix μ) {s : ℕ} (hs : 0 < s)
    (hrow : A.rows * s = B.rows) (hcol : A.cols * s = B.cols)
    (hval : (kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix
      (Fin.cast hrow.symm) (Fin.cast hcol.symm) = B.val) :
    QuotientSigma.mk A = QuotientSigma.mk B := by
  apply Quotient.sound
  refine ⟨s, 1, hs, zero_lt_one, ?_⟩
  rw [PosMatrix.kronOne_one]
  rcases A with ⟨m, n, hm, hn, hrA, vA⟩
  rcases B with ⟨m', n', hm', hn', hrB, vB⟩
  change m * s = m' at hrow
  change n * s = n' at hcol
  subst hrow; subst hcol
  have hv : kroneckerReindex vA (1 : Matrix (Fin s) (Fin s) ℝ) = vB := by simpa using hval
  subst hv
  rfl

section WithPosRatio

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaOfPos {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaOfPos {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- Expansion of any element `⟨A⟩ ∈ Σ_μ` as a finite linear combination of `stdUnitElem`s
(proof of Proposition 14). -/
theorem mk_eq_sum_stdUnitElem {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) {k : ℕ} (hk : 0 < k)
    (hr : ((k * p : ℕ) : ℚ) / ((k * q : ℕ) : ℚ) = μ)
    (M : Matrix (Fin (k * p)) (Fin (k * q)) ℝ) :
    QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr, M⟩ =
      ∑ i : Fin (k * p), ∑ j : Fin (k * q), M i j • stdUnitElem hp hq hrat hk i j := by
  have hmat : M = ∑ i : Fin (k * p), ∑ j : Fin (k * q), M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
  have hhom : ∀ (S : Finset (Fin (k * p)))
      (f : Fin (k * p) → Matrix (Fin (k * p)) (Fin (k * q)) ℝ),
      QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr, ∑ i ∈ S, f i⟩ =
        ∑ i ∈ S,
          QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr, f i⟩ := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      exact (QuotientSigma.sta_mk_same_dim (Nat.mul_pos hk hp) (Nat.mul_pos hk hq) hr _ _).symm
  have hhom2 : ∀ (T : Finset (Fin (k * q)))
      (g : Fin (k * q) → Matrix (Fin (k * p)) (Fin (k * q)) ℝ),
      QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr, ∑ j ∈ T, g j⟩ =
        ∑ j ∈ T,
          QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr, g j⟩ := by
    intro T g
    classical
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)
    | @insert b T hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
      exact (QuotientSigma.sta_mk_same_dim (Nat.mul_pos hk hp) (Nat.mul_pos hk hq) hr _ _).symm
  conv_lhs => rw [hmat]
  simp only [hhom, hhom2]
  rfl

/-- **Proposition 14 (generating set, Equation (16))**: For `μ = p / q` with
`Nat.Coprime p q`, the countable set `{⟨E^{kp × kq}_{ij}⟩ | k ≥ 1}` spans `(Σ_μ, ∔)`. -/
theorem span_stdUnitElem_eq_top {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) :
    Submodule.span ℝ (Set.range fun idx : StdUnitIndex p q ↦
      stdUnitElem hp hq hrat idx.1.2 idx.2.1 idx.2.2) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Quotient.inductionOn x fun A ↦ ?_
  obtain ⟨k, hk, hrows, hcols⟩ := exists_mul_dim_of_coprime hp hq hcop hrat A
  have hr : ((k * p : ℕ) : ℚ) / ((k * q : ℕ) : ℚ) = μ := by
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    push_cast; rw [mul_div_mul_left _ _ hk', hrat]
  have hA_eq : QuotientSigma.mk A =
      QuotientSigma.mk ⟨k * p, k * q, Nat.mul_pos hk hp, Nat.mul_pos hk hq, hr,
        A.val.submatrix (Fin.cast hrows.symm) (Fin.cast hcols.symm)⟩ := by
    refine mk_eq_of_kronOne_submatrix A _ zero_lt_one
      ((mul_one A.rows).trans hrows) ((mul_one A.cols).trans hcols) ?_
    ext i j
    simp only [Matrix.submatrix_apply, kroneckerReindex_apply,
      Fin.divNat, Nat.div_one]
    have h1 : ∀ (x y : Fin 1), (1 : Matrix (Fin 1) (Fin 1) ℝ) x y = 1 := fun x y ↦ by
      rw [Subsingleton.elim x y]; exact Matrix.one_apply_eq _
    rw [h1, mul_one]
    rfl
  change QuotientSigma.mk A ∈ _
  rw [hA_eq, mk_eq_sum_stdUnitElem hp hq hrat hk hr]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨k, hk⟩, i, j⟩, rfl⟩)

/-- **Remark (lines 467–476)**: For every `l ≥ 1`, the tail `{⟨E^{kp × kq}_{ij}⟩ | k ≥ l}`
still spans `(Σ_μ, ∔)`. -/
theorem stdUnitElem_tail_span {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) {l : ℕ} (hl : 0 < l) :
    Submodule.span ℝ {x : QuotientSigma μ | ∃ (k : ℕ) (hk : 0 < k) (_hkl : l ≤ k)
      (i : Fin (k * p)) (j : Fin (k * q)), x = stdUnitElem hp hq hrat hk i j} = ⊤ := by
  have hspan := span_stdUnitElem_eq_top (μ := μ) hp hq hcop hrat
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨⟨⟨k, hk⟩, i, j⟩, rfl⟩
  have hlk : 0 < l * k := Nat.mul_pos hl hk
  have hle : l ≤ l * k := Nat.le_mul_of_pos_right l hk
  have hr : (((l * k) * p : ℕ) : ℚ) / (((l * k) * q : ℕ) : ℚ) = μ := by
    have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    push_cast
    rw [mul_assoc (l : ℚ), mul_assoc (l : ℚ), mul_div_mul_left _ _ hl',
      mul_div_mul_left _ _ hk', hrat]
  have heq : stdUnitElem hp hq hrat hk i j =
      QuotientSigma.mk ⟨(l * k) * p, (l * k) * q, Nat.mul_pos hlk hp, Nat.mul_pos hlk hq, hr,
        (kroneckerReindex (Matrix.single i j (1 : ℝ)) (1 : Matrix (Fin l) (Fin l) ℝ)).submatrix
          (Fin.cast (by ring)) (Fin.cast (by ring))⟩ :=
    mk_eq_of_kronOne_submatrix _ _ hl (by dsimp [stdRatioUnit]; ring)
      (by dsimp [stdRatioUnit]; ring) rfl
  change stdUnitElem hp hq hrat hk i j ∈ _
  rw [heq, mk_eq_sum_stdUnitElem hp hq hrat hlk hr]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l * k, hlk, hle, a, b, rfl⟩)

private theorem stdUnitElem_lift {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (i : Fin (k * p)) (j : Fin (k * q))
    (hr : (((k * s) * p : ℕ) : ℚ) / (((k * s) * q : ℕ) : ℚ) = μ) :
    stdUnitElem hp hq hrat hk i j =
      QuotientSigma.mk ⟨(k * s) * p, (k * s) * q, Nat.mul_pos (Nat.mul_pos hk hs) hp,
        Nat.mul_pos (Nat.mul_pos hk hs) hq, hr,
        (kroneckerReindex (Matrix.single i j (1 : ℝ)) (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix
          (Fin.cast (by ring)) (Fin.cast (by ring))⟩ :=
  mk_eq_of_kronOne_submatrix _ _ hs (by dsimp [stdRatioUnit]; ring)
    (by dsimp [stdRatioUnit]; ring) rfl

/-- **Proposition 14 (infinite dimension)**: `(Σ_μ, ∔)` is not finite-dimensional. -/
theorem not_finiteDimensional_quotientSigma {μ : ℚ} [Fact (0 < μ)] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) :
    ¬ FiniteDimensional ℝ (QuotientSigma μ) := by
  intro hfd
  have hfg : (⊤ : Submodule ℝ (QuotientSigma μ)).FG := Module.Finite.fg_top
  obtain ⟨S₀, hS₀_span⟩ := hfg
  have hspan := span_stdUnitElem_eq_top (μ := μ) hp hq hcop hrat
  have hmem_S₀ : ∀ x ∈ S₀, ∃ f : StdUnitIndex p q →₀ ℝ,
      f.sum (fun idx r ↦ r • stdUnitElem hp hq hrat idx.1.2 idx.2.1 idx.2.2) = x := by
    intro x _
    have hx : x ∈ Submodule.span ℝ (Set.range fun idx : StdUnitIndex p q ↦
        stdUnitElem hp hq hrat idx.1.2 idx.2.1 idx.2.2) := by
      rw [hspan]; trivial
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  choose f_of hf_of using hmem_S₀
  classical
  let U : Finset (StdUnitIndex p q) :=
    S₀.attach.biUnion fun x ↦ (f_of x.1 x.2).support
  let S : Finset (QuotientSigma μ) :=
    U.image fun idx ↦ stdUnitElem hp hq hrat idx.1.2 idx.2.1 idx.2.2
  have hS_span : Submodule.span ℝ (S : Set (QuotientSigma μ)) = ⊤ := by
    rw [eq_top_iff, ← hS₀_span, Submodule.span_le]
    intro x hx
    rw [← hf_of x hx, Finsupp.sum]
    refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    refine ⟨idx, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, hidx⟩
  let l := max 1 (U.sup fun idx ↦ idx.1.1)
  have hl : 0 < l := Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let k₀ := l + 1
  have hk₀ : 0 < k₀ := Nat.succ_pos l
  have h1_lt_k₀q : 1 < k₀ * q :=
    Nat.lt_of_lt_of_le one_lt_two (Nat.mul_le_mul (by omega : 2 ≤ k₀) hq)
  let target := stdUnitElem hp hq hrat hk₀ ⟨0, Nat.mul_pos hk₀ hp⟩ ⟨1, h1_lt_k₀q⟩
  have hmem : target ∈ Submodule.span ℝ (S : Set (QuotientSigma μ)) := by
    rw [hS_span]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp hmem
  let T := Nat.lcm k₀ (U.lcm fun idx ↦ idx.1.1)
  have hUlcm_pos : 0 < U.lcm fun idx ↦ idx.1.1 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U' _ ih =>
      rw [Finset.lcm_insert]
      exact Nat.lcm_pos a.1.2 ih
  have hT_pos : 0 < T := Nat.lcm_pos hk₀ hUlcm_pos
  have hrT : ((T * p : ℕ) : ℚ) / ((T * q : ℕ) : ℚ) = μ := by
    have hT' : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT_pos)
    push_cast; rw [mul_div_mul_left _ _ hT', hrat]
  let s₀ := T / k₀
  have hk₀_dvd : k₀ ∣ T := Nat.dvd_lcm_left _ _
  have hs₀ : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd hT_pos hk₀_dvd) hk₀
  have hs₀_mul : k₀ * s₀ = T := Nat.mul_div_cancel' hk₀_dvd
  have hlift_x : ∀ x ∈ S, ∃ M : Matrix (Fin (T * p)) (Fin (T * q)) ℝ,
      x = QuotientSigma.mk ⟨T * p, T * q, Nat.mul_pos hT_pos hp, Nat.mul_pos hT_pos hq, hrT, M⟩ ∧
        M ⟨0, Nat.mul_pos hT_pos hp⟩ ⟨s₀, by nlinarith⟩ = 0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨idx, hidx_U, rfl⟩ := hx
    have hkx_dvd : idx.1.1 ∣ T := by
      have hdvd1 : idx.1.1 ∣ U.lcm (fun idx ↦ idx.1.1) := Finset.dvd_lcm hidx_U
      exact dvd_trans hdvd1 (Nat.dvd_lcm_right _ _)
    let sx := T / idx.1.1
    have hsx : 0 < sx := Nat.div_pos (Nat.le_of_dvd hT_pos hkx_dvd) idx.1.2
    have hsx_mul : idx.1.1 * sx = T := Nat.mul_div_cancel' hkx_dvd
    let M0 : Matrix (Fin (T * p)) (Fin (T * q)) ℝ :=
      (kroneckerReindex (Matrix.single idx.2.1 idx.2.2 (1 : ℝ))
        (1 : Matrix (Fin sx) (Fin sx) ℝ)).submatrix
        (Fin.cast (by rw [← hsx_mul]; ring)) (Fin.cast (by rw [← hsx_mul]; ring))
    refine ⟨M0, ?_, ?_⟩
    · exact mk_eq_of_kronOne_submatrix _ _ hsx
        (by dsimp [stdRatioUnit]; rw [← hsx_mul]; ring)
        (by dsimp [stdRatioUnit]; rw [← hsx_mul]; ring) rfl
    · have hnot_dvd : ¬ (sx ∣ s₀) := by
        intro hdvd
        have hdvd1 : T ∣ s₀ * idx.1.1 := by
          rw [← hsx_mul, mul_comm]
          exact Nat.mul_dvd_mul_right hdvd idx.1.1
        rw [← hs₀_mul, mul_comm k₀ s₀] at hdvd1
        have hk₀_le : k₀ ≤ idx.1.1 :=
          Nat.le_of_dvd idx.1.2 (Nat.dvd_of_mul_dvd_mul_left hs₀ hdvd1)
        have hsup : idx.1.1 ≤ U.sup (fun idx : StdUnitIndex p q ↦ idx.1.1) :=
          Finset.le_sup (f := fun idx : StdUnitIndex p q ↦ idx.1.1) hidx_U
        have hle_l : idx.1.1 ≤ l := le_trans hsup (le_max_right 1 _)
        omega
      dsimp [M0]
      simp only [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat,
        Fin.modNat, Nat.zero_mod]
      have hmod_ne : (0 : ℕ) ≠ s₀ % sx := fun h ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h.symm)
      simp [hmod_ne]
  choose M_of hM_eq hM_zero using hlift_x
  have hsum : ∑ x ∈ S, c x • x =
      QuotientSigma.mk ⟨T * p, T * q, Nat.mul_pos hT_pos hp, Nat.mul_pos hT_pos hq, hrT,
        ∑ x ∈ S.attach, c x.1 • M_of x.1 x.2⟩ := by
    have hattach : ∑ x ∈ S, c x • x = ∑ x ∈ S.attach, c x.1 • x.1 :=
      (Finset.sum_attach S fun x ↦ c x • x).symm
    rw [hattach]
    classical
    induction S.attach using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)
    | @insert a S' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      conv_lhs => arg 1; arg 2; rw [hM_eq a.1 a.2]
      change QuotientSigma.sta (QuotientSigma.smul (c a.1) _) _ = _
      rw [QuotientSigma.smul_mk]
      exact QuotientSigma.sta_mk_same_dim (Nat.mul_pos hT_pos hp) (Nat.mul_pos hT_pos hq) hrT _ _
  let M_rhs : Matrix (Fin (T * p)) (Fin (T * q)) ℝ :=
    (kroneckerReindex (Matrix.single ⟨0, Nat.mul_pos hk₀ hp⟩ ⟨1, h1_lt_k₀q⟩ (1 : ℝ))
      (1 : Matrix (Fin s₀) (Fin s₀) ℝ)).submatrix
      (Fin.cast (by rw [← hs₀_mul]; ring)) (Fin.cast (by rw [← hs₀_mul]; ring))
  have htarget_eq : target =
      QuotientSigma.mk ⟨T * p, T * q, Nat.mul_pos hT_pos hp, Nat.mul_pos hT_pos hq, hrT, M_rhs⟩ :=
    mk_eq_of_kronOne_submatrix _ _ hs₀ (by dsimp [target, stdRatioUnit]; rw [← hs₀_mul]; ring)
      (by dsimp [target, stdRatioUnit]; rw [← hs₀_mul]; ring) rfl
  rw [hsum, htarget_eq] at hc
  have hequiv := Quotient.exact hc.2
  rcases hequiv with ⟨u, v, hu, hv, huv⟩
  have huv_eq : u = v :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hT_pos hp) (congr_arg PosMatrix.rows huv)
  subst huv_eq
  have hs₀_lt_Tq : s₀ < T * q := by
    rw [← hs₀_mul]
    have h1 : 1 * s₀ < (k₀ * q) * s₀ := Nat.mul_lt_mul_of_pos_right h1_lt_k₀q hs₀
    have h2 : 1 * s₀ = s₀ := one_mul s₀
    have h3 : (k₀ * q) * s₀ = k₀ * s₀ * q := by ring
    rwa [h2, h3] at h1
  let idxR : Fin ((T * p) * u) :=
    ⟨0 * u, by rw [zero_mul]; exact Nat.mul_pos (Nat.mul_pos hT_pos hp) hu⟩
  let idxC : Fin ((T * q) * u) :=
    ⟨s₀ * u, Nat.mul_lt_mul_of_pos_right hs₀_lt_Tq hu⟩
  have hentry : ((RatioMatrix.mk (T * p) (T * q) (Nat.mul_pos hT_pos hp) (Nat.mul_pos hT_pos hq) hrT
      (∑ x ∈ S.attach, c x.1 • M_of x.1 x.2)).toPosMatrix.kronOne hu).val idxR idxC =
    ((RatioMatrix.mk (T * p) (T * q) (Nat.mul_pos hT_pos hp) (Nat.mul_pos hT_pos hq) hrT
      M_rhs).toPosMatrix.kronOne hu).val idxR idxC := by
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y)
        (hr : (T * p) * u = X.rows) (hc : (T * q) * u = X.cols)
        (hr' : X.rows = Y.rows) (hc' : X.cols = Y.cols)
        (i₀ : Fin ((T * p) * u)) (j₀ : Fin ((T * q) * u)),
        X.val (Fin.cast hr i₀) (Fin.cast hc j₀) =
          Y.val (Fin.cast (hr.trans hr') i₀) (Fin.cast (hc.trans hc') j₀) := by
      intro X Y h _ _ _ _ _ _; subst h; rfl
    exact hsub huv rfl rfl rfl rfl idxR idxC
  have hlhs_entry : ((RatioMatrix.mk (T * p) (T * q)
      (Nat.mul_pos hT_pos hp) (Nat.mul_pos hT_pos hq) hrT
      (∑ x ∈ S.attach, c x.1 • M_of x.1 x.2)).toPosMatrix.kronOne hu).val idxR idxC =
    (∑ x ∈ S.attach, c x.1 • M_of x.1 x.2)
      (finProdFinEquiv.symm idxR).1 (finProdFinEquiv.symm idxC).1 *
    (1 : Matrix (Fin u) (Fin u) ℝ)
      (finProdFinEquiv.symm idxR).2 (finProdFinEquiv.symm idxC).2 := by
    erw [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val, kroneckerReindex_apply]
    rfl
  have hrhs_entry : ((RatioMatrix.mk (T * p) (T * q)
      (Nat.mul_pos hT_pos hp) (Nat.mul_pos hT_pos hq) hrT
      M_rhs).toPosMatrix.kronOne hu).val idxR idxC =
    M_rhs (finProdFinEquiv.symm idxR).1 (finProdFinEquiv.symm idxC).1 *
    (1 : Matrix (Fin u) (Fin u) ℝ)
      (finProdFinEquiv.symm idxR).2 (finProdFinEquiv.symm idxC).2 := by
    erw [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val, kroneckerReindex_apply]
    rfl
  rw [hlhs_entry, hrhs_entry] at hentry
  have hr0 : (finProdFinEquiv.symm idxR).1 = ⟨0, Nat.mul_pos hT_pos hp⟩ := by
    ext; dsimp [idxR, finProdFinEquiv]; rw [zero_mul, Nat.zero_div]
  have hc0 : (finProdFinEquiv.symm idxC).1 = ⟨s₀, hs₀_lt_Tq⟩ := by
    ext; dsimp [idxC, finProdFinEquiv]; rw [Nat.mul_div_cancel _ hu]
  have hr1 : (finProdFinEquiv.symm idxR).2 = ⟨0, hu⟩ := by
    ext; dsimp [idxR, finProdFinEquiv]; rw [zero_mul, Nat.zero_mod]
  have hc1 : (finProdFinEquiv.symm idxC).2 = ⟨0, hu⟩ := by
    ext; dsimp [idxC, finProdFinEquiv]; rw [Nat.mul_mod_left]
  rw [hr0, hc0, hr1, hc1] at hentry
  have hlhs0 : (∑ x ∈ S.attach, c x.1 • M_of x.1 x.2)
      ⟨0, Nat.mul_pos hT_pos hp⟩ ⟨s₀, hs₀_lt_Tq⟩ = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hM_zero x.1 x.2, smul_eq_zero]; exact Or.inr rfl
  have hrhs1 : M_rhs ⟨0, Nat.mul_pos hT_pos hp⟩ ⟨s₀, hs₀_lt_Tq⟩ = 1 := by
    dsimp [M_rhs]
    simp only [kroneckerReindex_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.divNat, Fin.modNat, Nat.zero_div, Nat.zero_mod, Nat.div_self hs₀, Nat.mod_self,
      and_self, ↓reduceIte, mul_one]
  rw [hlhs0, hrhs1, zero_mul, one_mul] at hentry
  exact zero_ne_one hentry

end WithPosRatio

end GeneratingSet

section BasisSpanning

/-- Coprimality condition `gcd(i, j₁ + 1, j₂ + 1) = 1` unifying `𝓓_μ` (`j₁ = j₂`) and
`𝓝_μ` (`j₁ ≠ j₂`) in 0-indexed coordinates (Equation (19)). -/
def IsBasisCoprime (i j₁ j₂ : ℕ) : Prop :=
  Nat.gcd i (Nat.gcd (j₁ + 1) (j₂ + 1)) = 1

@[simp]
theorem isBasisCoprime_iff (i j₁ j₂ : ℕ) :
    IsBasisCoprime i j₁ j₂ ↔ Nat.gcd i (Nat.gcd (j₁ + 1) (j₂ + 1)) = 1 := Iff.rfl

instance (i j₁ j₂ : ℕ) : Decidable (IsBasisCoprime i j₁ j₂) :=
  inferInstanceAs (Decidable (Nat.gcd i (Nat.gcd (j₁ + 1) (j₂ + 1)) = 1))

/-- Countable index type for `𝓓_μ ∪ 𝓝_μ` (Equations (18)–(19)): tuples
`(k, l, ⟨i, hi⟩, (j₁, j₂))` with `0 ≤ k < p`, `0 ≤ l < q`, `0 < i`, `0 ≤ j₁, j₂ < i`, and
`gcd(i, j₁ + 1, j₂ + 1) = 1`. -/
abbrev BasisIndex (p q : ℕ) : Type :=
  {idx : Fin p × Fin q × (i : {i : ℕ // 0 < i}) × (Fin i.1 × Fin i.1) //
    IsBasisCoprime idx.2.2.1.1 idx.2.2.2.1.1 idx.2.2.2.2.1}

/-- The Kronecker matrix unit `E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}` in `𝓜_μ`. -/
def basisRatioMat {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hrat : (p : ℚ) / (q : ℚ) = μ)
    (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i) (j₁ j₂ : Fin i) : RatioMatrix μ where
  rows := p * i
  cols := q * i
  rows_pos := Nat.mul_pos hp hi
  cols_pos := Nat.mul_pos hq hi
  ratio_eq := by
    have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)
    push_cast
    rw [mul_div_mul_right _ _ hi', hrat]
  val := kroneckerReindex (Matrix.single k l 1) (Matrix.single j₁ j₂ 1)

@[simp]
theorem basisRatioMat_rows {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) :
    (basisRatioMat hp hq hrat k l hi j₁ j₂).rows = p * i := rfl

@[simp]
theorem basisRatioMat_cols {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) :
    (basisRatioMat hp hq hrat k l hi j₁ j₂).cols = q * i := rfl

@[simp]
theorem basisRatioMat_val {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) :
    (basisRatioMat hp hq hrat k l hi j₁ j₂).val =
      kroneckerReindex (Matrix.single k l 1) (Matrix.single j₁ j₂ 1) := rfl

/-- Equivalence class `⟨E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}⟩ ∈ Σ_μ` indexed by `BasisIndex p q`. -/
noncomputable def basisElem {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (idx : BasisIndex p q) : QuotientSigma μ :=
  QuotientSigma.mk (basisRatioMat hp hq hrat idx.1.1 idx.1.2.1 idx.1.2.2.1.2
    idx.1.2.2.2.1 idx.1.2.2.2.2)

/-- **Footnote 1**: Every matrix unit `E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}` is irreducible in `𝓜`,
since it has a unique nonzero entry whereas `B ⊗ I_s` for `s ≥ 2` has at least `s ≥ 2` nonzero
entries whenever `B ≠ 0`. -/
theorem isIrreducible_basisRatioMat {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) :
    IsIrreducible (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix := by
  rintro ⟨B, s, hs, heq⟩
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le zero_lt_two hs
  let r₀ : Fin (p * i) := finProdFinEquiv (k, j₁)
  let c₀ : Fin (q * i) := finProdFinEquiv (l, j₂)
  have hval1 : (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val r₀ c₀ = 1 := by
    change kroneckerReindex (Matrix.single k l (1 : ℝ)) (Matrix.single j₁ j₂ (1 : ℝ)) r₀ c₀ = 1
    dsimp only [r₀, c₀]
    rw [kroneckerReindex_apply_finProdFinEquiv]
    simp
  have hrows : p * i = B.rows * s := congr_arg PosMatrix.rows heq
  have hcols : q * i = B.cols * s := congr_arg PosMatrix.cols heq
  have hval_eq : ∀ (a : Fin (p * i)) (b : Fin (q * i)),
      (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val a b =
        (B.kronOne hs_pos).val (Fin.cast hrows a) (Fin.cast hcols b) := by
    intro a b
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y) (hr : p * i = X.rows) (hc : q * i = X.cols)
        (hr' : X.rows = Y.rows) (hc' : X.cols = Y.cols),
        X.val (Fin.cast hr a) (Fin.cast hc b) =
          Y.val (Fin.cast (hr.trans hr') a) (Fin.cast (hc.trans hc') b) := by
      intro X Y h _ _ _ _
      subst h
      rfl
    exact hsub heq rfl rfl hrows hcols
  have h1 := hval_eq r₀ c₀
  rw [hval1] at h1
  symm at h1
  change kroneckerReindex B.val (1 : Matrix (Fin s) (Fin s) ℝ)
      (Fin.cast hrows r₀) (Fin.cast hcols c₀) = 1 at h1
  rw [kroneckerReindex_apply] at h1
  obtain ⟨br, hbr⟩ : ∃ br, br = (Fin.cast hrows r₀).divNat := ⟨_, rfl⟩
  obtain ⟨bc, hbc⟩ : ∃ bc, bc = (Fin.cast hcols c₀).divNat := ⟨_, rfl⟩
  rw [← hbr, ← hbc] at h1
  have hB_ne : B.val br bc ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact one_ne_zero h1.symm
  let p0 : Fin (B.rows * s) := finProdFinEquiv (br, ⟨0, hs_pos⟩)
  let q0 : Fin (B.cols * s) := finProdFinEquiv (bc, ⟨0, hs_pos⟩)
  let p1 : Fin (B.rows * s) := finProdFinEquiv (br, ⟨1, hs⟩)
  let q1 : Fin (B.cols * s) := finProdFinEquiv (bc, ⟨1, hs⟩)
  have hval_eq' : ∀ (a' : Fin (B.rows * s)) (b' : Fin (B.cols * s)),
      (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val
        (Fin.cast hrows.symm a') (Fin.cast hcols.symm b') =
        kroneckerReindex B.val (1 : Matrix (Fin s) (Fin s) ℝ) a' b' := by
    intro a' b'
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y)
        (hr : B.rows * s = X.rows) (hc : B.cols * s = X.cols)
        (hr' : X.rows = Y.rows) (hc' : X.cols = Y.cols),
        X.val (Fin.cast hr a') (Fin.cast hc b') =
          Y.val (Fin.cast (hr.trans hr') a') (Fin.cast (hc.trans hc') b') := by
      intro X Y h _ _ _ _
      subst h
      rfl
    exact hsub heq hrows.symm hcols.symm hrows hcols
  have hp0_ne : (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val
      (Fin.cast hrows.symm p0) (Fin.cast hcols.symm q0) ≠ 0 := by
    rw [hval_eq' p0 q0, kroneckerReindex_apply]
    have hp0_1 : p0.divNat = br :=
      congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (br, ⟨0, hs_pos⟩))
    have hq0_1 : q0.divNat = bc :=
      congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (bc, ⟨0, hs_pos⟩))
    have hp0_2 : p0.modNat = ⟨0, hs_pos⟩ :=
      congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (br, ⟨0, hs_pos⟩))
    have hq0_2 : q0.modNat = ⟨0, hs_pos⟩ :=
      congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (bc, ⟨0, hs_pos⟩))
    rw [hp0_1, hq0_1, hp0_2, hq0_2, Matrix.one_apply_eq, mul_one]
    exact hB_ne
  have hp1_ne : (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val
      (Fin.cast hrows.symm p1) (Fin.cast hcols.symm q1) ≠ 0 := by
    rw [hval_eq' p1 q1, kroneckerReindex_apply]
    have hp1_1 : p1.divNat = br :=
      congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (br, ⟨1, hs⟩))
    have hq1_1 : q1.divNat = bc :=
      congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply (bc, ⟨1, hs⟩))
    have hp1_2 : p1.modNat = ⟨1, hs⟩ :=
      congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (br, ⟨1, hs⟩))
    have hq1_2 : q1.modNat = ⟨1, hs⟩ :=
      congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply (bc, ⟨1, hs⟩))
    rw [hp1_1, hq1_1, hp1_2, hq1_2, Matrix.one_apply_eq, mul_one]
    exact hB_ne
  have huniq : ∀ (a : Fin (p * i)) (b : Fin (q * i)),
      (basisRatioMat hp hq hrat k l hi j₁ j₂).toPosMatrix.val a b ≠ 0 → a = r₀ := by
    intro a b hab
    change kroneckerReindex (Matrix.single k l (1 : ℝ)) (Matrix.single j₁ j₂ (1 : ℝ)) a b ≠ 0 at hab
    rw [kroneckerReindex_apply] at hab
    have hab' : ¬ ((if k = (finProdFinEquiv.symm a).1 ∧ l = (finProdFinEquiv.symm b).1
          then (1 : ℝ) else 0) *
        (if j₁ = (finProdFinEquiv.symm a).2 ∧ j₂ = (finProdFinEquiv.symm b).2
          then 1 else 0) = 0) := hab
    simp only [mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      Classical.not_not] at hab'
    dsimp [r₀]
    apply finProdFinEquiv.symm.injective
    simp only [finProdFinEquiv.symm_apply_apply]
    ext
    · exact congr_arg Fin.val hab'.1.1.symm
    · exact congr_arg Fin.val hab'.2.1.symm
  have heq0 := huniq _ _ hp0_ne
  have heq1 := huniq _ _ hp1_ne
  have hp01 : p0 = p1 := by
    have h := congr_arg Fin.val (heq0.trans heq1.symm)
    exact Fin.ext h
  have h01 : (0 : ℕ) = 1 := by
    have h := congr_arg (fun x : Fin (B.rows * s) ↦ (finProdFinEquiv.symm x).2.1) hp01
    simp [p0, p1] at h
  exact zero_ne_one h01

section WithPosRatioSpan

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaSpan {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaSpan {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- Telescoping one-step GCD decomposition of `⟨E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}⟩`
(Equations (22) and (25)): if `d = gcd(i, j₁ + 1, j₂ + 1) > 1`, then
`E^{i × i}_{j₁ j₂}` equals `E^{i' × i'}_{j₁' j₂'} ⊗ I_d` minus the `d - 1` shifted units
`E^{i × i}_{j₁ - t, j₂ - t}` for `1 ≤ t < d`. -/
private theorem basisRatioMat_gcd_step {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) (d : ℕ) (hd_eq : d = Nat.gcd i (Nat.gcd (j₁.1 + 1) (j₂.1 + 1)))
    (hd : 1 < d) :
    have hd_pos : 0 < d := Nat.lt_trans zero_lt_one hd
    have hd_i : d ∣ i := hd_eq ▸ Nat.gcd_dvd_left _ _
    have hd_j1 : d ∣ j₁.1 + 1 :=
      hd_eq ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hd_j2 : d ∣ j₂.1 + 1 :=
      hd_eq ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hi' : 0 < i / d := Nat.div_pos (Nat.le_of_dvd hi hd_i) hd_pos
    have hj1' : (j₁.1 + 1) / d - 1 < i / d := by
      have hpos : 0 < (j₁.1 + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd_j1) hd_pos
      have hle : (j₁.1 + 1) / d ≤ i / d := Nat.div_le_div_right j₁.2
      omega
    have hj2' : (j₂.1 + 1) / d - 1 < i / d := by
      have hpos : 0 < (j₂.1 + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd_j2) hd_pos
      have hle : (j₂.1 + 1) / d ≤ i / d := Nat.div_le_div_right j₂.2
      omega
    QuotientSigma.mk (basisRatioMat hp hq hrat k l hi' ⟨(j₁.1 + 1) / d - 1, hj1'⟩
        ⟨(j₂.1 + 1) / d - 1, hj2'⟩) =
      QuotientSigma.mk (basisRatioMat hp hq hrat k l hi j₁ j₂) +
        ∑ t ∈ Finset.Ico 1 d,
          QuotientSigma.mk (basisRatioMat hp hq hrat k l hi
            ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
            ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩) := by
  intro hd_pos hd_i hd_j1 hd_j2 hi' hj1' hj2'
  have hr : ((p * i : ℕ) : ℚ) / ((q * i : ℕ) : ℚ) = μ := by
    have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)
    push_cast; rw [mul_div_mul_right _ _ hi_ne, hrat]
  have hlift : QuotientSigma.mk (basisRatioMat hp hq hrat k l hi'
        ⟨(j₁.1 + 1) / d - 1, hj1'⟩ ⟨(j₂.1 + 1) / d - 1, hj2'⟩) =
      QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr,
        (kroneckerReindex (basisRatioMat hp hq hrat k l hi' ⟨(j₁.1 + 1) / d - 1, hj1'⟩
          ⟨(j₂.1 + 1) / d - 1, hj2'⟩).val (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
          (Fin.cast (by dsimp [basisRatioMat]; rw [mul_assoc, Nat.div_mul_cancel hd_i]))
          (Fin.cast (by dsimp [basisRatioMat]; rw [mul_assoc, Nat.div_mul_cancel hd_i]))⟩ :=
    mk_eq_of_kronOne_submatrix _ _ hd_pos
      (by dsimp [basisRatioMat]; rw [mul_assoc, Nat.div_mul_cancel hd_i])
      (by dsimp [basisRatioMat]; rw [mul_assoc, Nat.div_mul_cancel hd_i]) rfl
  let M_head : Matrix (Fin (p * i)) (Fin (q * i)) ℝ :=
    kroneckerReindex (Matrix.single k l 1) (Matrix.single j₁ j₂ 1)
  let M_tail : ℕ → Matrix (Fin (p * i)) (Fin (q * i)) ℝ := fun t ↦
    kroneckerReindex (Matrix.single k l 1) (Matrix.single
      ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
      ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩ (1 : ℝ))
  have hsum_eq : QuotientSigma.mk (basisRatioMat hp hq hrat k l hi j₁ j₂) +
      ∑ t ∈ Finset.Ico 1 d,
        QuotientSigma.mk (basisRatioMat hp hq hrat k l hi
          ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
          ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩) =
      QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr,
        M_head + ∑ t ∈ Finset.Ico 1 d, M_tail t⟩ := by
    have hfold : ∀ (S : Finset ℕ) (f : ℕ → Matrix (Fin (p * i)) (Fin (q * i)) ℝ),
        ∑ t ∈ S, QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr, f t⟩ =
          QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr,
            ∑ t ∈ S, f t⟩ := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)).symm
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        exact QuotientSigma.sta_mk_same_dim (Nat.mul_pos hp hi) (Nat.mul_pos hq hi) hr _ _
    have hhead : QuotientSigma.mk (basisRatioMat hp hq hrat k l hi j₁ j₂) =
        QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr, M_head⟩ := rfl
    have htail : ∀ t, QuotientSigma.mk (basisRatioMat hp hq hrat k l hi
          ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
          ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩) =
        QuotientSigma.mk ⟨p * i, q * i, Nat.mul_pos hp hi, Nat.mul_pos hq hi, hr, M_tail t⟩ :=
      fun _ ↦ rfl
    simp only [hhead, htail, hfold]
    exact QuotientSigma.sta_mk_same_dim (Nat.mul_pos hp hi) (Nat.mul_pos hq hi) hr _ _
  rw [hlift, hsum_eq]
  congr 2
  ext a b
  have hj1_eq : ((j₁.1 + 1) / d) * d = j₁.1 + 1 := Nat.div_mul_cancel hd_j1
  have hj2_eq : ((j₂.1 + 1) / d) * d = j₂.1 + 1 := Nat.div_mul_cancel hd_j2
  have hd_le_j1 : d ≤ j₁.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_j1
  have hd_le_j2 : d ≤ j₂.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_j2
  have hi_eq : (i / d) * d = i := Nat.div_mul_cancel hd_i
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, basisRatioMat,
    M_head, M_tail, kroneckerReindex_apply, Matrix.single_apply, Matrix.one_apply,
    Fin.ext_iff, Fin.divNat, Fin.modNat]
  change ((if k.1 = a.1 / d / (i / d) ∧ l.1 = b.1 / d / (i / d) then (1 : ℝ) else 0) *
      if (j₁.1 + 1) / d - 1 = a.1 / d % (i / d) ∧ (j₂.1 + 1) / d - 1 = b.1 / d % (i / d) then 1
      else 0) *
    (if a.1 % d = b.1 % d then 1 else 0) =
    (if k.1 = a.1 / i ∧ l.1 = b.1 / i then 1 else 0) *
      (if j₁.1 = a.1 % i ∧ j₂.1 = b.1 % i then 1 else 0) +
    ∑ x ∈ Finset.Ico 1 d,
      (if k.1 = a.1 / i ∧ l.1 = b.1 / i then 1 else 0) *
        (if j₁.1 - x = a.1 % i ∧ j₂.1 - x = b.1 % i then 1 else 0)
  have ha_div : a.1 / d / (i / d) = a.1 / i := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d (i / d), hi_eq]
  have hb_div : b.1 / d / (i / d) = b.1 / i := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d (i / d), hi_eq]
  have ha_rem : a.1 / d % (i / d) = (a.1 % i) / d := by
    have h1 : a.1 = d * ((i / d) * (a.1 / i)) + a.1 % i := by
      calc
        a.1 = i * (a.1 / i) + a.1 % i := (Nat.div_add_mod a.1 i).symm
        _ = (i / d * d) * (a.1 / i) + a.1 % i := by rw [hi_eq]
        _ = d * ((i / d) * (a.1 / i)) + a.1 % i := by ring
    have h2 : a.1 / d = (i / d) * (a.1 / i) + (a.1 % i) / d := by
      conv_lhs => rw [h1]
      exact Nat.mul_add_div hd_pos _ _
    rw [h2, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d (i / d), hi_eq]; exact Nat.mod_lt a.1 hi))
  have hb_rem : b.1 / d % (i / d) = (b.1 % i) / d := by
    have h1 : b.1 = d * ((i / d) * (b.1 / i)) + b.1 % i := by
      calc
        b.1 = i * (b.1 / i) + b.1 % i := (Nat.div_add_mod b.1 i).symm
        _ = (i / d * d) * (b.1 / i) + b.1 % i := by rw [hi_eq]
        _ = d * ((i / d) * (b.1 / i)) + b.1 % i := by ring
    have h2 : b.1 / d = (i / d) * (b.1 / i) + (b.1 % i) / d := by
      conv_lhs => rw [h1]
      exact Nat.mul_add_div hd_pos _ _
    rw [h2, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d (i / d), hi_eq]; exact Nat.mod_lt b.1 hi))
  rw [ha_div, hb_div, ha_rem, hb_rem]
  have hlin_of_q : ∀ (x y : ℕ), d ∣ y + 1 → x / d = (y + 1) / d - 1 →
      x = (y + 1 - d) + x % d := by
    intro x y hdy hxq
    have hy_eq : ((y + 1) / d) * d = y + 1 := Nat.div_mul_cancel hdy
    have hx_d : d * (x / d) + x % d = x := Nat.div_add_mod x d
    have hmul : d * ((y + 1) / d - 1) = y + 1 - d := by
      rw [mul_comm, Nat.sub_mul, one_mul, hy_eq]
    rw [hxq, hmul] at hx_d
    exact hx_d.symm
  have hq_of_t : ∀ (t y : ℕ), t < d → d ∣ y + 1 →
      (y - t) / d = (y + 1) / d - 1 ∧ (y - t) % d = d - 1 - t := by
    intro t y ht hdy
    have hy_eq : ((y + 1) / d) * d = y + 1 := Nat.div_mul_cancel hdy
    have hd_le : d ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdy
    have hmul : d * ((y + 1) / d - 1) = y + 1 - d := by
      rw [mul_comm, Nat.sub_mul, one_mul, hy_eq]
    have hdecomp : y - t = d * ((y + 1) / d - 1) + (d - 1 - t) := by omega
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - 1 - t < d), add_zero]
    · conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d - 1 - t < d)]
  have ha_mod_d : (a.1 % i) % d = a.1 % d := Nat.mod_mod_of_dvd a.1 hd_i
  have hb_mod_d : (b.1 % i) % d = b.1 % d := Nat.mod_mod_of_dvd b.1 hd_i
  have ha_lt_d : a.1 % d < d := Nat.mod_lt a.1 hd_pos
  have hb_lt_d : b.1 % d < d := Nat.mod_lt b.1 hd_pos
  by_cases hkl : a.1 / i = k.1 ∧ b.1 / i = l.1
  · rcases hkl with ⟨hak, hbl⟩
    simp only [hak, hbl, and_self, ↓reduceIte, one_mul]
    by_cases hrem : a.1 % d = b.1 % d ∧
        (a.1 % i) / d = (j₁.1 + 1) / d - 1 ∧ (b.1 % i) / d = (j₂.1 + 1) / d - 1
    · rcases hrem with ⟨hmod_d, hq1, hq2⟩
      have ha_lin : a.1 % i = (j₁.1 + 1 - d) + a.1 % d := by
        have h := hlin_of_q (a.1 % i) j₁.1 hd_j1 hq1; rwa [ha_mod_d] at h
      have hb_lin : b.1 % i = (j₂.1 + 1 - d) + b.1 % d := by
        have h := hlin_of_q (b.1 % i) j₂.1 hd_j2 hq2; rwa [hb_mod_d] at h
      simp only [hmod_d, ↓reduceIte, mul_one]
      have hq1' : (j₁.1 + 1) / d - 1 = (a.1 % i) / d := hq1.symm
      have hq2' : (j₂.1 + 1) / d - 1 = (b.1 % i) / d := hq2.symm
      simp only [hq1', hq2', and_self, ↓reduceIte]
      by_cases ha_top : a.1 % i = j₁.1
      · have hb_top : b.1 % i = j₂.1 := by omega
        simp only [ha_top, hb_top, and_self, ↓reduceIte, left_eq_add]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Ico] at hx
        have hne : j₁.1 - x ≠ j₁.1 := by omega
        simp [hne]
      · have ht_mem : j₁.1 - a.1 % i ∈ Finset.Ico 1 d := by
          rw [Finset.mem_Ico]; omega
        have h0_ne : ¬ (j₁.1 = a.1 % i ∧ j₂.1 = b.1 % i) := fun h ↦ ha_top h.1.symm
        simp only [h0_ne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (j₁.1 - a.1 % i)]
        · have hd_sub1 : (j₁.1 + 1 - d) + d = j₁.1 + 1 := Nat.sub_add_cancel hd_le_j1
          have hd_sub2 : (j₂.1 + 1 - d) + d = j₂.1 + 1 := Nat.sub_add_cancel hd_le_j2
          have ha_le : a.1 % i ≤ j₁.1 := Nat.le_of_add_le_add_right <| by
            calc
              a.1 % i + d = (j₁.1 + 1 - d) + d + a.1 % d := by rw [ha_lin]; ring
              _ = j₁.1 + 1 + a.1 % d := by rw [hd_sub1]
              _ ≤ j₁.1 + d := by omega
          have hb_le : b.1 % i ≤ j₂.1 := Nat.le_of_add_le_add_right <| by
            calc
              b.1 % i + d = (j₂.1 + 1 - d) + d + b.1 % d := by rw [hb_lin]; ring
              _ = j₂.1 + 1 + b.1 % d := by rw [hd_sub2]
              _ ≤ j₂.1 + d := by omega
          have hsub1 : j₁.1 - (j₁.1 - a.1 % i) = a.1 % i := Nat.sub_sub_self ha_le
          have hadd1 : (j₁.1 - a.1 % i) + (j₁.1 + 1 + a.1 % d) = j₁.1 + d := by
            calc
              (j₁.1 - a.1 % i) + (j₁.1 + 1 + a.1 % d) =
                  (j₁.1 - a.1 % i) + ((j₁.1 + 1 - d) + d + a.1 % d) := by rw [hd_sub1]
              _ = ((j₁.1 - a.1 % i) + a.1 % i) + d := by rw [ha_lin]; ring
              _ = j₁.1 + d := by rw [Nat.sub_add_cancel ha_le]
          have hadd2 : (j₂.1 - b.1 % i) + (j₂.1 + 1 + b.1 % d) = j₂.1 + d := by
            calc
              (j₂.1 - b.1 % i) + (j₂.1 + 1 + b.1 % d) =
                  (j₂.1 - b.1 % i) + ((j₂.1 + 1 - d) + d + b.1 % d) := by rw [hd_sub2]
              _ = ((j₂.1 - b.1 % i) + b.1 % i) + d := by rw [hb_lin]; ring
              _ = j₂.1 + d := by rw [Nat.sub_add_cancel hb_le]
          have hdiff : j₁.1 - a.1 % i = j₂.1 - b.1 % i := by
            apply Nat.add_right_cancel (m := 1 + a.1 % d)
            apply Nat.add_right_cancel (m := j₁.1 + j₂.1)
            calc
              j₁.1 - a.1 % i + (1 + a.1 % d) + (j₁.1 + j₂.1) =
                  ((j₁.1 - a.1 % i) + (j₁.1 + 1 + a.1 % d)) + j₂.1 := by ring
              _ = j₁.1 + d + j₂.1 := by rw [hadd1]
              _ = ((j₂.1 - b.1 % i) + (j₂.1 + 1 + b.1 % d)) + j₁.1 := by rw [hadd2]; ring
              _ = j₂.1 - b.1 % i + (1 + a.1 % d) + (j₁.1 + j₂.1) := by rw [hmod_d]; ring
          have hsub2 : j₂.1 - (j₁.1 - a.1 % i) = b.1 % i := by
            rw [hdiff]; exact Nat.sub_sub_self hb_le
          simp [hsub1, hsub2]
        · intro t ht hne
          rw [Finset.mem_Ico] at ht
          have ht_le : t ≤ j₁.1 := by omega
          have hsub_ne : j₁.1 - t ≠ a.1 % i := fun h ↦
            hne (by rw [← h]; exact (Nat.sub_sub_self ht_le).symm)
          simp [hsub_ne]
        · intro hnot; exact absurd ht_mem hnot
    · have hlhs0 : ¬ ((a.1 % i) / d = (j₁.1 + 1) / d - 1 ∧
          (b.1 % i) / d = (j₂.1 + 1) / d - 1 ∧ a.1 % d = b.1 % d) := fun h ↦
        hrem ⟨h.2.2, h.1, h.2.1⟩
      have hlhs_val : (if (j₁.1 + 1) / d - 1 = (a.1 % i) / d ∧
            (j₂.1 + 1) / d - 1 = (b.1 % i) / d then (1 : ℝ) else 0) *
          (if a.1 % d = b.1 % d then 1 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1.1.symm, h1.2.symm, h2⟩ hlhs0
        · ring
        · ring
        · ring
      rw [hlhs_val]
      have hrhs0 : ¬ (j₁.1 = a.1 % i ∧ j₂.1 = b.1 % i) := by
        rintro ⟨hj1_a, hj2_b⟩
        apply hlhs0
        have h1 := hq_of_t 0 j₁.1 hd_pos hd_j1
        have h2 := hq_of_t 0 j₂.1 hd_pos hd_j2
        simp only [Nat.sub_zero] at h1 h2
        refine ⟨?_, ?_, ?_⟩
        · rw [← hj1_a]; exact h1.1
        · rw [← hj2_b]; exact h2.1
        · rw [← ha_mod_d, ← hb_mod_d, ← hj1_a, ← hj2_b]; exact h1.2.trans h2.2.symm
      have hrhs_t : ∀ t ∈ Finset.Ico 1 d, ¬ (j₁.1 - t = a.1 % i ∧ j₂.1 - t = b.1 % i) := by
        intro t ht ⟨ha_t, hb_t⟩
        rw [Finset.mem_Ico] at ht
        apply hlhs0
        have h1 := hq_of_t t j₁.1 ht.2 hd_j1
        have h2 := hq_of_t t j₂.1 ht.2 hd_j2
        refine ⟨?_, ?_, ?_⟩
        · rw [← ha_t]; exact h1.1
        · rw [← hb_t]; exact h2.1
        · rw [← ha_mod_d, ← hb_mod_d, ← ha_t, ← hb_t]; exact h1.2.trans h2.2.symm
      simp only [hrhs0, ↓reduceIte, zero_add]
      exact (Finset.sum_eq_zero fun t ht ↦ by simp [hrhs_t t ht]).symm
  · have hkl' : ¬ (k.1 = a.1 / i ∧ l.1 = b.1 / i) := fun h ↦ hkl ⟨h.1.symm, h.2.symm⟩
    simp [hkl']

/-- Every Kronecker unit `⟨E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}⟩` lies in the `ℝ`-span of
`basisElem` (Equations (22) and (25)). -/
theorem basisRatioMat_mem_span {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) {i : ℕ} (hi : 0 < i)
    (j₁ j₂ : Fin i) :
    QuotientSigma.mk (basisRatioMat hp hq hrat k l hi j₁ j₂) ∈
      Submodule.span ℝ (Set.range (basisElem hp hq hrat)) := by
  induction hj : j₁.1 using Nat.strong_induction_on generalizing j₁ j₂ with
  | ind n ih =>
    subst hj
    by_cases hcop : IsBasisCoprime i j₁.1 j₂.1
    · exact Submodule.subset_span ⟨⟨⟨k, l, ⟨i, hi⟩, j₁, j₂⟩, hcop⟩, rfl⟩
    · set d := Nat.gcd i (Nat.gcd (j₁.1 + 1) (j₂.1 + 1))
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hi
      have hd_gt : 1 < d := by
        dsimp [IsBasisCoprime] at hcop
        omega
      have hd_i : d ∣ i := Nat.gcd_dvd_left _ _
      have hd_j1 : d ∣ j₁.1 + 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hd_j2 : d ∣ j₂.1 + 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hi' : 0 < i / d := Nat.div_pos (Nat.le_of_dvd hi hd_i) hd_pos
      have hj1_pos : 0 < (j₁.1 + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd_j1) hd_pos
      have hj2_pos : 0 < (j₂.1 + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd_j2) hd_pos
      have hj1' : (j₁.1 + 1) / d - 1 < i / d := by
        have hle : (j₁.1 + 1) / d ≤ i / d := Nat.div_le_div_right j₁.2
        omega
      have hj2' : (j₂.1 + 1) / d - 1 < i / d := by
        have hle : (j₂.1 + 1) / d ≤ i / d := Nat.div_le_div_right j₂.2
        omega
      have hcop' : IsBasisCoprime (i / d) ((j₁.1 + 1) / d - 1) ((j₂.1 + 1) / d - 1) := by
        dsimp [IsBasisCoprime]
        rw [Nat.sub_add_cancel hj1_pos, Nat.sub_add_cancel hj2_pos]
        have hg1 : Nat.gcd (j₁.1 + 1) (j₂.1 + 1) =
            d * Nat.gcd ((j₁.1 + 1) / d) ((j₂.1 + 1) / d) := by
          have hd_g : d ∣ Nat.gcd (j₁.1 + 1) (j₂.1 + 1) := Nat.gcd_dvd_right _ _
          have h1 := Nat.gcd_mul_left d ((j₁.1 + 1) / d) ((j₂.1 + 1) / d)
          rw [Nat.mul_div_cancel' hd_j1, Nat.mul_div_cancel' hd_j2] at h1
          exact h1
        have hg2 : d = d * Nat.gcd (i / d) (Nat.gcd ((j₁.1 + 1) / d) ((j₂.1 + 1) / d)) := by
          calc
            d = Nat.gcd i (Nat.gcd (j₁.1 + 1) (j₂.1 + 1)) := rfl
            _ = Nat.gcd (d * (i / d)) (d * Nat.gcd ((j₁.1 + 1) / d) ((j₂.1 + 1) / d)) := by
              rw [Nat.mul_div_cancel' hd_i, ← hg1]
            _ = d * Nat.gcd (i / d) (Nat.gcd ((j₁.1 + 1) / d) ((j₂.1 + 1) / d)) :=
              Nat.gcd_mul_left _ _ _
        exact Nat.eq_of_mul_eq_mul_left hd_pos (hg2.symm.trans (mul_one d).symm)
      have hstep := basisRatioMat_gcd_step hp hq hrat k l hi j₁ j₂ d rfl hd_gt
      have htop_mem : QuotientSigma.mk (basisRatioMat hp hq hrat k l hi'
          ⟨(j₁.1 + 1) / d - 1, hj1'⟩ ⟨(j₂.1 + 1) / d - 1, hj2'⟩) ∈
          Submodule.span ℝ (Set.range (basisElem hp hq hrat)) :=
        Submodule.subset_span ⟨⟨⟨k, l, ⟨i / d, hi'⟩,
          ⟨(j₁.1 + 1) / d - 1, hj1'⟩, ⟨(j₂.1 + 1) / d - 1, hj2'⟩⟩, hcop'⟩, rfl⟩
      have htail_mem : ∑ t ∈ Finset.Ico 1 d,
          QuotientSigma.mk (basisRatioMat hp hq hrat k l hi
            ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
            ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩) ∈
          Submodule.span ℝ (Set.range (basisElem hp hq hrat)) := by
        refine Submodule.sum_mem _ fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        have hd_le : d ≤ j₁.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_j1
        have hlt : j₁.1 - t < j₁.1 := by omega
        exact ih (j₁.1 - t) hlt ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
          ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩ rfl
      have hdiff : QuotientSigma.mk (basisRatioMat hp hq hrat k l hi'
            ⟨(j₁.1 + 1) / d - 1, hj1'⟩ ⟨(j₂.1 + 1) / d - 1, hj2'⟩) -
          ∑ t ∈ Finset.Ico 1 d,
            QuotientSigma.mk (basisRatioMat hp hq hrat k l hi
              ⟨j₁.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩
              ⟨j₂.1 - t, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩) ∈
          Submodule.span ℝ (Set.range (basisElem hp hq hrat)) :=
        Submodule.sub_mem _ htop_mem htail_mem
      rwa [hstep, add_sub_cancel_right] at hdiff

/-- **Theorem 15 part (i) (spanning)**: `𝓓_μ ∪ 𝓝_μ` spans `(Σ_μ, ∔)`. -/
theorem span_basisElem_eq_top {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) :
    Submodule.span ℝ (Set.range (basisElem hp hq hrat)) = ⊤ := by
  have hspan := span_stdUnitElem_eq_top (μ := μ) hp hq hcop hrat
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨⟨⟨i, hi⟩, r, c⟩, rfl⟩
  let k : Fin p := (finProdFinEquiv.symm (Fin.cast (mul_comm i p) r)).1
  let j₁ : Fin i := (finProdFinEquiv.symm (Fin.cast (mul_comm i p) r)).2
  let l : Fin q := (finProdFinEquiv.symm (Fin.cast (mul_comm i q) c)).1
  let j₂ : Fin i := (finProdFinEquiv.symm (Fin.cast (mul_comm i q) c)).2
  have heq : stdUnitElem hp hq hrat hi r c =
      QuotientSigma.mk (basisRatioMat hp hq hrat k l hi j₁ j₂) := by
    refine mk_eq_of_kronOne_submatrix _ _ zero_lt_one
      (by dsimp [stdRatioUnit, basisRatioMat]; rw [mul_one, mul_comm i p])
      (by dsimp [stdRatioUnit, basisRatioMat]; rw [mul_one, mul_comm i q]) ?_
    ext a b
    dsimp [stdRatioUnit, basisRatioMat] at a b ⊢
    simp only [Matrix.submatrix_apply, kroneckerReindex_apply,
      Matrix.single_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat,
      Nat.mod_one, Nat.div_one, ↓reduceIte, mul_one]
    have hk : k.1 = r.1 / i := rfl
    have hl : l.1 = c.1 / i := rfl
    have hj1 : j₁.1 = r.1 % i := rfl
    have hj2 : j₂.1 = c.1 % i := rfl
    rw [hk, hl, hj1, hj2]
    change (if r.1 = a.1 ∧ c.1 = b.1 then (1 : ℝ) else 0) =
      (if r.1 / i = a.1 / i ∧ c.1 / i = b.1 / i then 1 else 0) *
        (if r.1 % i = a.1 % i ∧ c.1 % i = b.1 % i then 1 else 0)
    by_cases h1 : r.1 = a.1 ∧ c.1 = b.1
    · rcases h1 with ⟨hr_eq, hc_eq⟩
      simp [hr_eq, hc_eq]
    · have h2 : ¬ ((r.1 / i = a.1 / i ∧ c.1 / i = b.1 / i) ∧
          (r.1 % i = a.1 % i ∧ c.1 % i = b.1 % i)) := by
        rintro ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩⟩
        apply h1
        refine ⟨?_, ?_⟩
        · rw [← Nat.div_add_mod r.1 i, ← Nat.div_add_mod a.1 i, hd1, hm1]
        · rw [← Nat.div_add_mod c.1 i, ← Nat.div_add_mod b.1 i, hd2, hm2]
      simp only [h1, ↓reduceIte]
      by_cases h3 : r.1 / i = a.1 / i ∧ c.1 / i = b.1 / i
      · have h4 : ¬ (r.1 % i = a.1 % i ∧ c.1 % i = b.1 % i) := fun h4 ↦ h2 ⟨h3, h4⟩
        simp [h3, h4]
      · simp [h3]
  change stdUnitElem hp hq hrat hi r c ∈ _
  rw [heq]
  exact basisRatioMat_mem_span hp hq hrat k l hi j₁ j₂

end WithPosRatioSpan

end BasisSpanning

end Papers.arxiv_1608_01578
