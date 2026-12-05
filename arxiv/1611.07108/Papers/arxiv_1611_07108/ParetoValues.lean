module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Tien-Son Pham, Nguyen Van
   Tuyen, "On the existence of Pareto solutions for polynomial vector optimization problems",
   arXiv:1611.07108, https://arxiv.org/abs/1611.07108, DOI:
   https://doi.org/10.1007/s10107-018-1271-7. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_1611_07108.Preliminaries

/-!
# Pareto Values, Pareto Solutions, and Semi-Algebraicity

Formalizes Subsection 3.1 under standard Lean axioms for Do Sang Kim, Tien-Son Pham, and
Nguyen Van Tuyen, *On the existence of Pareto solutions for polynomial vector optimization
problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.paretoValues`,
  `Papers.arxiv_1611_07108.weakParetoValues`,
  `Papers.arxiv_1611_07108.paretoSolutions`,
  `Papers.arxiv_1611_07108.weakParetoSolutions`: Pareto values, weak Pareto values, Pareto
  solutions, weak Pareto solutions, and their equivalences with `Multiobjective.IsEfficient` and
  `Multiobjective.IsWeaklyEfficient`.
- `Papers.arxiv_1611_07108.paretoValues_subset_weakParetoValues`,
  `Papers.arxiv_1611_07108.paretoValues_eq_weakParetoValues_eq_singleton_iInf`,
  `Papers.arxiv_1611_07108.example31iMap`,
  `Papers.arxiv_1611_07108.example31iiMap`,
  `Papers.arxiv_1611_07108.IsEuclidSemialgebraicMap.isEuclidSemialgebraic_paretoValues`,
  `Papers.arxiv_1611_07108.IsEuclidSemialgebraicMap.finite_connectedComponents_paretoValues`:
  Pareto value inclusion, strictness witness, scalar collapse, unattained Pareto values on open
  images (including the open positive quadrant), and semi-algebraicity / finite connected
  components without continuity.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`:
- Section 3.1 (lines 207–285): Definition 3.1, Remark 3.1(i)–(iii), Example 3.1(i)–(ii),
  Remark 3.2.
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma continuous_toLp_fun {m : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → Fin m → ℝ} (hg : ∀ i, Continuous fun x ↦ g x i) :
    Continuous fun x ↦ WithLp.toLp 2 (g x) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
    (continuous_pi hg)
section ParetoValues

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {t : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}

/-- The set of **Pareto values** of the unconstrained vector optimization problem:
$\mathrm{val}(\mathrm{VP}) = \{t \in \mathrm{cl}\,f(\mathbb{R}^n) \mid \forall x \in \mathbb{R}^n,
f(x) \notin \{t\} - (\mathbb{R}^m_+ \setminus \{0\})\}$. -/
def paretoValues (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {t | t ∈ _root_.closure (Set.range f) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      f x ∉ {y : EuclideanSpace ℝ (Fin m) |
        ∃ v ∈ nonnegOrthant m \ {(0 : EuclideanSpace ℝ (Fin m))}, y = t - v}}

theorem paretoValues_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoValues f = {t | t ∈ _root_.closure (Set.range f) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        f x ∉ {y | ∃ v ∈ nonnegOrthant m \ {(0 : EuclideanSpace ℝ (Fin m))}, y = t - v}} :=
  rfl

@[simp, grind =]
theorem mem_paretoValues_iff :
    t ∈ paretoValues f ↔ t ∈ _root_.closure (Set.range f) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        f x ∉ {y | ∃ v ∈ nonnegOrthant m \ {(0 : EuclideanSpace ℝ (Fin m))}, y = t - v} :=
  Iff.rfl

/-- Coordinatewise dominance form of `paretoValues`: $t \in \mathrm{val}(\mathrm{VP})$ iff
$t \in \mathrm{cl}\,f(\mathbb{R}^n)$ and every $x$ with $f(x) \le t$ satisfies $f(x) = t$. -/
theorem mem_paretoValues_iff_euclidLE :
    t ∈ paretoValues f ↔
      t ∈ _root_.closure (Set.range f) ∧ ∀ x, euclidLE (f x) t → f x = t := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_nonnegOrthant_iff, mem_singleton_iff, not_exists,
    not_and]
  constructor
  · intro h hle
    by_contra hne
    refine h (t - f x) ⟨fun i ↦ sub_nonneg.mpr (hle i), sub_ne_zero.mpr (Ne.symm hne)⟩ ?_
    exact (sub_sub_cancel t (f x)).symm
  · rintro h v ⟨hv0, hvne⟩ hfx
    rw [hfx] at h
    have hle : euclidLE (t - v) t := fun i ↦ sub_le_self (t i) (hv0 i)
    exact hvne (sub_eq_self.mp (h hle))

/-- The set of **weak Pareto values** of the unconstrained vector optimization problem:
$\mathrm{val}^w(\mathrm{VP}) = \{t \in \mathrm{cl}\,f(\mathbb{R}^n) \mid \forall x \in \mathbb{R}^n,
f(x) \notin \{t\} - \mathrm{int}\,\mathbb{R}^m_+\}$. -/
def weakParetoValues (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {t | t ∈ _root_.closure (Set.range f) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      f x ∉ {y : EuclideanSpace ℝ (Fin m) | ∃ v ∈ _root_.interior (nonnegOrthant m), y = t - v}}

theorem weakParetoValues_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    weakParetoValues f = {t | t ∈ _root_.closure (Set.range f) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        f x ∉ {y | ∃ v ∈ _root_.interior (nonnegOrthant m), y = t - v}} :=
  rfl

@[simp, grind =]
theorem mem_weakParetoValues_iff :
    t ∈ weakParetoValues f ↔ t ∈ _root_.closure (Set.range f) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        f x ∉ {y | ∃ v ∈ _root_.interior (nonnegOrthant m), y = t - v} :=
  Iff.rfl

/-- Coordinatewise strict-inequality characterization of `weakParetoValues`. -/
theorem mem_weakParetoValues_iff_forall_lt :
    t ∈ weakParetoValues f ↔
      t ∈ _root_.closure (Set.range f) ∧ ∀ x, ¬ ∀ i, f x i < t i := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp only [mem_ofPred_eq, interior_nonnegOrthant, not_exists, not_and]
  constructor
  · intro h hlt
    exact h (t - f x) (fun i ↦ sub_pos.mpr (hlt i)) (sub_sub_cancel t (f x)).symm
  · rintro h v hv hfx
    exact h fun j ↦ by rw [hfx]; exact sub_lt_self (t j) (hv j)

/-- The set of **Pareto solutions**: $\mathrm{sol}(\mathrm{VP}) = \{x^* \in \mathbb{R}^n \mid
f(x^*) \in \mathrm{val}(\mathrm{VP})\}$. -/
def paretoSolutions (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | f xStar ∈ paretoValues f}

theorem paretoSolutions_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoSolutions f = {xStar | f xStar ∈ paretoValues f} := rfl

@[simp, grind =]
theorem mem_paretoSolutions_iff : xStar ∈ paretoSolutions f ↔ f xStar ∈ paretoValues f := Iff.rfl

theorem paretoSolutions_eq_preimage : paretoSolutions f = f ⁻¹' paretoValues f := rfl

/-- The set of **weak Pareto solutions**: $\mathrm{sol}^w(\mathrm{VP}) = \{x^* \in \mathbb{R}^n
\mid f(x^*) \in \mathrm{val}^w(\mathrm{VP})\}$. -/
def weakParetoSolutions (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | f xStar ∈ weakParetoValues f}

theorem weakParetoSolutions_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    weakParetoSolutions f = {xStar | f xStar ∈ weakParetoValues f} := rfl

@[simp, grind =]
theorem mem_weakParetoSolutions_iff :
    xStar ∈ weakParetoSolutions f ↔ f xStar ∈ weakParetoValues f := Iff.rfl

theorem weakParetoSolutions_eq_preimage : weakParetoSolutions f = f ⁻¹' weakParetoValues f := rfl

/-- Bridge from `paretoSolutions` to `Multiobjective.IsEfficient`. -/
theorem mem_paretoSolutions_iff_isEfficient :
    xStar ∈ paretoSolutions f ↔ Multiobjective.IsEfficient Set.univ (fun x ↦ (f x).ofLp) xStar := by
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE,
    Multiobjective.isEfficient_univ_iff]
  have hcl : f xStar ∈ _root_.closure (Set.range f) := subset_closure ⟨xStar, rfl⟩
  simp only [hcl, true_and]
  constructor
  · intro h x hlt
    have hle : euclidLE (f x) (f xStar) := fun i ↦ (Pi.lt_def.mp hlt).1 i
    have heq : f x = f xStar := h x hle
    exact (Pi.lt_def.mp hlt).2.elim fun i hi ↦ hi.ne (congrArg (fun v ↦ v i) heq)
  · intro h x hle
    by_contra hne
    have hlt : (f x).ofLp < (f xStar).ofLp := by
      rw [Pi.lt_def]
      refine ⟨fun i ↦ hle i, ?_⟩
      by_contra hnot
      push Not at hnot
      exact hne (by ext i; exact le_antisymm (hle i) (hnot i))
    exact h x hlt

/-- Bridge from `weakParetoSolutions` to `Multiobjective.IsWeaklyEfficient`. -/
theorem mem_weakParetoSolutions_iff_isWeaklyEfficient :
    xStar ∈ weakParetoSolutions f ↔
      Multiobjective.IsWeaklyEfficient Set.univ (fun x ↦ (f x).ofLp) xStar := by
  rw [mem_weakParetoSolutions_iff, mem_weakParetoValues_iff_forall_lt,
    Multiobjective.isWeaklyEfficient_univ_iff]
  have hcl : f xStar ∈ _root_.closure (Set.range f) := subset_closure ⟨xStar, rfl⟩
  simp only [hcl, true_and, Multiobjective.stronglyDominates_iff]

/-- For $m \ge 1$, every Pareto value is a weak Pareto value. -/
theorem paretoValues_subset_weakParetoValues (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoValues f ⊆ weakParetoValues f := by
  intro t ht
  rw [mem_paretoValues_iff_euclidLE] at ht
  rw [mem_weakParetoValues_iff_forall_lt]
  refine ⟨ht.1, fun x hlt ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have heq := ht.2 x fun i ↦ (hlt i).le
  exact (hlt i₀).ne (congrArg (fun v ↦ v i₀) heq)

/-- For $m \ge 1$, every Pareto solution is a weak Pareto solution. -/
theorem paretoSolutions_subset_weakParetoSolutions (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    paretoSolutions f ⊆ weakParetoSolutions f :=
  fun _ hx ↦ paretoValues_subset_weakParetoValues hm f hx

/-- Strict-inclusion witness: for $f(x) = (x^2, 0)$ from $\mathbb{R}^1$ to $\mathbb{R}^2$,
$\mathrm{val}(\mathrm{VP}) \subsetneq \mathrm{val}^w(\mathrm{VP})$. -/
theorem exists_polynomialMap_paretoValues_ssubset_weakParetoValues :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsPolynomialMap f ∧ paretoValues f ⊂ weakParetoValues f := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 ^ 2, 0]
  refine ⟨f, ⟨![X 0 ^ 2, 0], fun x i ↦ by fin_cases i <;> simp [f]⟩,
    paretoValues_subset_weakParetoValues (by decide) f, ?_⟩
  intro hsub
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have ht_weak : t ∈ weakParetoValues f := by
    rw [mem_weakParetoValues_iff_forall_lt]
    refine ⟨subset_closure ⟨WithLp.toLp 2 ![1], by ext i; fin_cases i <;> simp [f, t]⟩,
      fun x hlt ↦ ?_⟩
    have h1 := hlt 1
    simp [f, t] at h1
  have ht_pareto : t ∈ paretoValues f := hsub ht_weak
  rw [mem_paretoValues_iff_euclidLE] at ht_pareto
  have hzero : f 0 = t := ht_pareto.2 0 fun i ↦ by fin_cases i <;> simp [f, t]
  have h0 : (f 0) 0 = t 0 := congrArg (fun v ↦ v 0) hzero
  simp [f, t] at h0

/-- Scalar collapse ($m = 1$): when $f$ is bounded from below,
$\mathrm{val}(\mathrm{VP}) = \mathrm{val}^w(\mathrm{VP}) = \{\inf_{x \in \mathbb{R}^n} f(x)\}$. -/
theorem paretoValues_eq_weakParetoValues_eq_singleton_iInf
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1))
    (hbdd : BddBelow (Set.range fun x ↦ f x 0)) :
    paretoValues f = {WithLp.toLp 2 ![⨅ x, f x 0]} ∧
      weakParetoValues f = {WithLp.toLp 2 ![⨅ x, f x 0]} := by
  let m0 : ℝ := ⨅ x, f x 0
  let v0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![m0]
  have hv0_mem : v0 ∈ paretoValues f := by
    rw [mem_paretoValues_iff_euclidLE]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m0 hε)
      refine ⟨f x, ⟨x, rfl⟩, ?_⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
      have hm0 : m0 ≤ f x 0 := ciInf_le hbdd x
      have hv00 : v0 0 = m0 := rfl
      rw [hv00, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · have hm0 : m0 ≤ f x 0 := ciInf_le hbdd x
      have hx0 : f x 0 ≤ m0 := by simpa [v0, m0] using hx 0
      ext i; fin_cases i; exact le_antisymm hx0 hm0
  have hsub : weakParetoValues f ⊆ {v0} := by
    intro t ht
    rw [mem_weakParetoValues_iff_forall_lt] at ht
    have hge : m0 ≤ t 0 := by
      have ht_cl : t 0 ∈ _root_.closure (Set.range fun x ↦ f x 0) := by
        have himg : coordCLM 1 0 '' _root_.closure (Set.range f) ⊆
            _root_.closure (coordCLM 1 0 '' Set.range f) :=
          image_closure_subset_closure_image (coordCLM 1 0).continuous
        have hmem : t 0 ∈ _root_.closure (coordCLM 1 0 '' Set.range f) :=
          himg ⟨t, ht.1, rfl⟩
        convert hmem using 2
        ext r
        simp only [mem_range, mem_image, exists_exists_eq_and]
        rfl
      rw [Metric.mem_closure_iff] at ht_cl
      by_contra hlt; push Not at hlt
      obtain ⟨y, ⟨x, rfl⟩, hy⟩ := ht_cl (m0 - t 0) (sub_pos.mpr hlt)
      have hm0 : m0 ≤ f x 0 := ciInf_le hbdd x
      rw [Real.dist_eq, abs_lt] at hy
      linarith [hy.1, hy.2]
    have hle : t 0 ≤ m0 := by
      refine le_ciInf fun x ↦ ?_
      have hnot := ht.2 x
      by_contra hlt; push Not at hlt
      exact hnot fun i ↦ by fin_cases i; exact hlt
    rw [mem_singleton_iff]
    ext i; fin_cases i; exact le_antisymm hle hge
  have h1 : paretoValues f = {v0} :=
    Subset.antisymm ((paretoValues_subset_weakParetoValues le_rfl f).trans hsub)
      (singleton_subset_iff.mpr hv0_mem)
  have h2 : weakParetoValues f = {v0} :=
    Subset.antisymm hsub
      (singleton_subset_iff.mpr (paretoValues_subset_weakParetoValues le_rfl f hv0_mem))
  exact ⟨h1, h2⟩

/-! #### Example 3.1(i) -/

/-- The polynomial map $f \colon \mathbb{R}^3 \to \mathbb{R}^2$ given by
$f(x_1, x_2, x_3) = (x_3, x_1^2 + (x_1 x_2 - 1)^2 + x_3^2)$. -/
noncomputable def example31iMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 2, x 0 ^ 2 + (x 0 * x 1 - 1) ^ 2 + x 2 ^ 2]

theorem example31iMap_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example31iMap x = WithLp.toLp 2 ![x 2, x 0 ^ 2 + (x 0 * x 1 - 1) ^ 2 + x 2 ^ 2] := rfl

theorem isPolynomialMap_example31iMap : IsPolynomialMap example31iMap := by
  refine ⟨![X 2, X 0 ^ 2 + (X 0 * X 1 - 1) ^ 2 + X 2 ^ 2], fun x i ↦ ?_⟩
  fin_cases i <;> simp [example31iMap]

/-- Range characterization: $f(\mathbb{R}^3) = \{(t_1, t_2) \in \mathbb{R}^2 \mid t_2 > t_1^2\}$. -/
theorem range_example31iMap :
    Set.range example31iMap = {t : EuclideanSpace ℝ (Fin 2) | t 0 ^ 2 < t 1} := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    change x 2 ^ 2 < x 0 ^ 2 + (x 0 * x 1 - 1) ^ 2 + x 2 ^ 2
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub,
        even_two, Even.neg_pow, one_pow, zero_add]
      linarith
    · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      have hsq : 0 ≤ (x 0 * x 1 - 1) ^ 2 := sq_nonneg _
      linarith
  · intro ht
    let δ : ℝ := √(t 1 - t 0 ^ 2)
    have hpos : 0 < t 1 - t 0 ^ 2 := sub_pos.mpr ht
    have hδne : δ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hδsq : δ ^ 2 = t 1 - t 0 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨WithLp.toLp 2 ![δ, δ⁻¹, t 0], ?_⟩
    ext i
    fin_cases i
    · rfl
    · change δ ^ 2 + (δ * δ⁻¹ - 1) ^ 2 + t 0 ^ 2 = t 1
      rw [mul_inv_cancel₀ hδne, sub_self, zero_pow (by decide), add_zero, hδsq]
      ring

/-- Openness of the image $f(\mathbb{R}^3)$ in $\mathbb{R}^2$. -/
theorem isOpen_range_example31iMap : IsOpen (Set.range example31iMap) := by
  rw [range_example31iMap]
  exact isOpen_lt ((coordCLM 2 0).continuous.pow 2) (coordCLM 2 1).continuous

private lemma closure_range_example31iMap :
    _root_.closure (Set.range example31iMap) = {t : EuclideanSpace ℝ (Fin 2) | t 0 ^ 2 ≤ t 1} := by
  rw [range_example31iMap]
  refine Subset.antisymm ?_ ?_
  · exact (isClosed_le ((coordCLM 2 0).continuous.pow 2)
      (coordCLM 2 1).continuous).closure_subset_iff.mpr fun _ ht ↦ ht.le
  · intro t ht
    change t 0 ^ 2 ≤ t 1 at ht
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0, t 1 + ε / 2]
    refine ⟨s, ?_, ?_⟩
    · change t 0 ^ 2 < t 1 + ε / 2; linarith
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hs0 : s 0 = t 0 := rfl
      have hs1 : s 1 = t 1 + ε / 2 := rfl
      rw [hs0, hs1, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, zero_pow (by decide), zero_add]
      have heq : t 1 - (t 1 + ε / 2) = -(ε / 2) := by ring
      rw [heq, abs_neg, abs_of_pos (half_pos hε), Real.sqrt_sq (half_pos hε).le]
      exact half_lt_self hε

/-- Exact Pareto value set for `example31iMap`:
$\mathrm{val}(\mathrm{VP}) = \mathrm{val}^w(\mathrm{VP}) = \{(t_1, t_2) \in \mathbb{R}^2 \mid
t_2 = t_1^2, t_1 \le 0\} \ne \emptyset$. -/
theorem paretoValues_example31iMap :
    paretoValues example31iMap = {t : EuclideanSpace ℝ (Fin 2) | t 1 = t 0 ^ 2 ∧ t 0 ≤ 0} := by
  ext t
  rw [mem_paretoValues_iff_euclidLE, closure_range_example31iMap]
  constructor
  · rintro ⟨htcl, hmin⟩
    change t 0 ^ 2 ≤ t 1 at htcl
    by_cases h0 : 0 < t 0
    · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t 0 ^ 2 / 2]
      have hu_mem : u ∈ Set.range example31iMap := by
        rw [range_example31iMap]
        change (0 : ℝ) ^ 2 < t 0 ^ 2 / 2
        nlinarith
      obtain ⟨x, hx⟩ := hu_mem
      have hle : euclidLE (example31iMap x) t := fun i ↦ by
        rw [hx]; fin_cases i
        · exact h0.le
        · change t 0 ^ 2 / 2 ≤ t 1; nlinarith
      have hfx := hmin x hle
      have h0eq : (example31iMap x) 0 = t 0 := congrArg (fun v ↦ v 0) hfx
      rw [hx] at h0eq
      simp only [u, Matrix.cons_val_zero] at h0eq
      linarith
    · push Not at h0
      have hnotlt : ¬ t 0 ^ 2 < t 1 := fun hlt ↦ by
        let ε : ℝ := (t 1 - t 0 ^ 2) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0, t 0 ^ 2 + ε]
        have hu_mem : u ∈ Set.range example31iMap := by
          rw [range_example31iMap]
          change t 0 ^ 2 < t 0 ^ 2 + ε; exact lt_add_of_pos_right _ hε
        obtain ⟨x, hx⟩ := hu_mem
        have hle : euclidLE (example31iMap x) t := fun i ↦ by
          rw [hx]; fin_cases i
          · exact le_rfl
          · change t 0 ^ 2 + ε ≤ t 1; dsimp [ε]; linarith
        have hfx := hmin x hle
        have h1eq : (example31iMap x) 1 = t 1 := congrArg (fun v ↦ v 1) hfx
        rw [hx] at h1eq
        have hu1 : u 1 = t 0 ^ 2 + ε := rfl
        rw [hu1] at h1eq
        dsimp [ε] at h1eq
        linarith
      exact ⟨le_antisymm (not_lt.mp hnotlt) htcl, h0⟩
  · rintro ⟨ht1, ht0⟩
    refine ⟨by change t 0 ^ 2 ≤ t 1; exact ht1.ge, fun x hle ↦ ?_⟩
    have hx_mem : example31iMap x ∈ Set.range example31iMap := ⟨x, rfl⟩
    rw [range_example31iMap] at hx_mem
    change example31iMap x 0 ^ 2 < example31iMap x 1 at hx_mem
    have h0 : example31iMap x 0 ≤ t 0 := hle 0
    have h1 : example31iMap x 1 ≤ t 1 := hle 1
    have hsq : t 0 ^ 2 ≤ example31iMap x 0 ^ 2 := by nlinarith
    linarith

theorem weakParetoValues_example31iMap :
    weakParetoValues example31iMap = {t : EuclideanSpace ℝ (Fin 2) | t 1 = t 0 ^ 2 ∧ t 0 ≤ 0} := by
  refine Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [mem_weakParetoValues_iff_forall_lt, closure_range_example31iMap] at ht
    obtain ⟨htcl, hmin⟩ := ht
    change t 0 ^ 2 ≤ t 1 at htcl
    by_cases h0 : 0 < t 0
    · obtain ⟨x, hx⟩ : (WithLp.toLp 2 ![0, t 0 ^ 2 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
          Set.range example31iMap := by
        rw [range_example31iMap]; change (0 : ℝ) ^ 2 < t 0 ^ 2 / 2; nlinarith
      exfalso
      refine hmin x fun i ↦ ?_
      rw [hx]; fin_cases i
      · simpa using h0
      · change t 0 ^ 2 / 2 < t 1; nlinarith
    · push Not at h0
      have hnotlt : ¬ t 0 ^ 2 < t 1 := fun hlt ↦ by
        let δ : ℝ := (t 1 - t 0 ^ 2) / 4
        have hδ : 0 < δ := by dsimp [δ]; linarith
        let η : ℝ := min (δ / (2 * (|t 0| + 1))) (1 / 2)
        have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
        have hη1 : η ≤ δ / (2 * (|t 0| + 1)) := min_le_left _ _
        have hη2 : η ≤ 1 / 2 := min_le_right _ _
        have hmul : 2 * (|t 0| + 1) * η ≤ δ :=
          (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (|t 0| + 1))).mp hη1
        have h1 : -t 0 ≤ |t 0| := neg_le_abs t 0
        have h2 : -2 * t 0 * η ≤ 2 * |t 0| * η := by nlinarith
        have h3 : η ^ 2 ≤ η := by nlinarith
        have hbound : (t 0 - η) ^ 2 + δ < t 1 := by
          have hsq : (t 0 - η) ^ 2 = t 0 ^ 2 - 2 * t 0 * η + η ^ 2 := by ring
          dsimp [δ] at hmul ⊢
          nlinarith
        let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0 - η, (t 0 - η) ^ 2 + δ]
        have hu_mem : u ∈ Set.range example31iMap := by
          rw [range_example31iMap]
          change (t 0 - η) ^ 2 < (t 0 - η) ^ 2 + δ
          linarith
        obtain ⟨x, hx⟩ := hu_mem
        refine hmin x fun i ↦ ?_
        rw [hx]; fin_cases i
        · change t 0 - η < t 0; linarith
        · exact hbound
      exact ⟨le_antisymm (not_lt.mp hnotlt) htcl, h0⟩
  · exact paretoValues_subset_weakParetoValues (by decide) example31iMap
      (paretoValues_example31iMap ▸ ht)

theorem nonempty_paretoValues_example31iMap : (paretoValues example31iMap).Nonempty := by
  refine ⟨0, ?_⟩
  rw [paretoValues_example31iMap]
  simp

theorem paretoValues_example31iMap_inter_range :
    paretoValues example31iMap ∩ Set.range example31iMap = ∅ := by
  rw [paretoValues_example31iMap, range_example31iMap, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht1, _⟩, ht2⟩
  change t 0 ^ 2 < t 1 at ht2
  linarith

theorem weakParetoValues_example31iMap_inter_range :
    weakParetoValues example31iMap ∩ Set.range example31iMap = ∅ := by
  rw [weakParetoValues_example31iMap, ← paretoValues_example31iMap]
  exact paretoValues_example31iMap_inter_range

theorem paretoSolutions_example31iMap : paretoSolutions example31iMap = ∅ := by
  rw [paretoSolutions_eq_preimage, eq_empty_iff_forall_notMem]
  intro x hx
  have hinter :
      example31iMap x ∈ paretoValues example31iMap ∩ Set.range example31iMap := ⟨hx, x, rfl⟩
  rw [paretoValues_example31iMap_inter_range] at hinter
  exact hinter

theorem weakParetoSolutions_example31iMap : weakParetoSolutions example31iMap = ∅ := by
  rw [weakParetoSolutions_eq_preimage, eq_empty_iff_forall_notMem]
  intro x hx
  have hinter :
      example31iMap x ∈ weakParetoValues example31iMap ∩ Set.range example31iMap := ⟨hx, x, rfl⟩
  rw [weakParetoValues_example31iMap_inter_range] at hinter
  exact hinter

/-! #### Example 3.1(ii) -/

/-- The polynomial map $f \colon \mathbb{R}^2 \to \mathbb{R}^2$ given by
$f(x_1, x_2) = ((x_1^2 x_2^4 + x_1^4 x_2^2 - x_2^2 - 1)^2 + x_1^6 x_2^4,\;
(x_1^6 x_2^2 + x_1^2 x_2^2 - x_1^2 - 1)^2 + x_1^6 x_2^4)$. -/
noncomputable def example31iiMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(x 0 ^ 2 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 2 - x 1 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4,
      (x 0 ^ 6 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 - x 0 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4]

theorem example31iiMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example31iiMap x = WithLp.toLp 2
      ![(x 0 ^ 2 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 2 - x 1 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4,
        (x 0 ^ 6 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 - x 0 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4] := rfl

theorem isPolynomialMap_example31iiMap : IsPolynomialMap example31iiMap := by
  refine ⟨![(X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 2 - X 1 ^ 2 - 1) ^ 2 + X 0 ^ 6 * X 1 ^ 4,
    (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 - 1) ^ 2 + X 0 ^ 6 * X 1 ^ 4],
    fun x i ↦ ?_⟩
  fin_cases i <;> simp [example31iiMap]

private def ex31iiP (u v : ℝ) : ℝ := u * v ^ 2 + u ^ 2 * v - v - 1
private def ex31iiQ (u v : ℝ) : ℝ := u ^ 3 * v + u * v - u - 1
private def ex31iiD (u : ℝ) : ℝ := u ^ 4 + 2 * u ^ 2 + u + 1
private def ex31iiB (u : ℝ) : ℝ := (u + 1) * (u ^ 2 + 1)
private def ex31iiDisc (b u : ℝ) : ℝ := b * ex31iiD u - u * (u + 1) ^ 2
private noncomputable def ex31iiVPlus (b u : ℝ) : ℝ :=
  (ex31iiB u + √(ex31iiDisc b u)) / (u * ex31iiD u)
private noncomputable def ex31iiPhi (b u : ℝ) : ℝ :=
  ex31iiP u (ex31iiVPlus b u) ^ 2 + u ^ 3 * ex31iiVPlus b u ^ 2

private lemma ex31ii_first_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 := by
  by_contra hle; push Not at hle
  have hp0 : 0 ≤ ex31iiP u v ^ 2 := sq_nonneg _
  have huv0 : 0 ≤ u ^ 3 * v ^ 2 := by positivity
  have hp_eq : ex31iiP u v ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp (by linarith : u ^ 3 * v ^ 2 = 0) with hu3 | hv2
  · obtain rfl : u = 0 := eq_zero_of_pow_eq_zero hu3
    dsimp [ex31iiP] at hp_eq; nlinarith
  · obtain rfl : v = 0 := eq_zero_of_pow_eq_zero hv2
    dsimp [ex31iiP] at hp_eq; nlinarith

private lemma ex31ii_second_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 := by
  by_contra hle; push Not at hle
  have hq0 : 0 ≤ ex31iiQ u v ^ 2 := sq_nonneg _
  have huv0 : 0 ≤ u ^ 3 * v ^ 2 := by positivity
  have hq_eq : ex31iiQ u v ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp (by linarith : u ^ 3 * v ^ 2 = 0) with hu3 | hv2
  · obtain rfl : u = 0 := eq_zero_of_pow_eq_zero hu3
    dsimp [ex31iiQ] at hq_eq; nlinarith
  · obtain rfl : v = 0 := eq_zero_of_pow_eq_zero hv2
    dsimp [ex31iiQ] at hq_eq; nlinarith

private lemma ex31iiD_pos (u : ℝ) : 0 < ex31iiD u := by
  dsimp [ex31iiD]; nlinarith [sq_nonneg (u ^ 2), sq_nonneg (u + 1 / 2)]
private lemma ex31iiB_pos {u : ℝ} (hu : 0 ≤ u) : 0 < ex31iiB u := by dsimp [ex31iiB]; positivity
private lemma continuous_ex31iiB : Continuous ex31iiB := by
  change Continuous fun u ↦ (u + 1) * (u ^ 2 + 1); fun_prop
private lemma continuous_ex31iiD : Continuous ex31iiD := by
  change Continuous fun u ↦ u ^ 4 + 2 * u ^ 2 + u + 1; fun_prop
private lemma continuous_ex31iiDisc (b : ℝ) : Continuous (ex31iiDisc b) :=
  (continuous_const.mul continuous_ex31iiD).sub
    (continuous_id.mul ((continuous_id.add continuous_const).pow 2))

private lemma ex31ii_quad_id (b u v : ℝ) :
    ex31iiD u * (ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 - b) =
      (u * ex31iiD u * v - ex31iiB u) ^ 2 - ex31iiDisc b u := by
  dsimp [ex31iiD, ex31iiQ, ex31iiB, ex31iiDisc]; ring

private lemma ex31iiVPlus_pos {b u : ℝ} (hu : 0 < u) : 0 < ex31iiVPlus b u := by
  dsimp [ex31iiVPlus]
  have hB : 0 < ex31iiB u := ex31iiB_pos hu.le; have hD : 0 < ex31iiD u := ex31iiD_pos u
  have hS : 0 ≤ √(ex31iiDisc b u) := Real.sqrt_nonneg _; positivity

private lemma ex31iiQ_vPlus_eq {b u : ℝ} (hu : 0 < u) (hdisc : 0 ≤ ex31iiDisc b u) :
    ex31iiQ u (ex31iiVPlus b u) ^ 2 + u ^ 3 * ex31iiVPlus b u ^ 2 = b := by
  have hD : 0 < ex31iiD u := ex31iiD_pos u; have huD_ne : u * ex31iiD u ≠ 0 := (mul_pos hu hD).ne'
  have hlin : u * ex31iiD u * ex31iiVPlus b u - ex31iiB u = √(ex31iiDisc b u) := by
    dsimp [ex31iiVPlus]; rw [mul_div_cancel₀ _ huD_ne, add_sub_cancel_left]
  have hquad := ex31ii_quad_id b u (ex31iiVPlus b u)
  rw [hlin, Real.sq_sqrt hdisc, sub_self] at hquad
  linarith [(mul_eq_zero.mp hquad).resolve_left hD.ne']

private lemma continuousOn_ex31iiVPlus (b : ℝ) : ContinuousOn (ex31iiVPlus b) (Set.Ioi 0) :=
  (continuous_ex31iiB.add (Real.continuous_sqrt.comp (continuous_ex31iiDisc b))).continuousOn.div
    (continuous_id.mul continuous_ex31iiD).continuousOn fun u hu ↦
    (mul_pos hu (ex31iiD_pos u)).ne'

private lemma continuousOn_ex31iiPhi (b : ℝ) : ContinuousOn (ex31iiPhi b) (Set.Ioi 0) := by
  have hv := continuousOn_ex31iiVPlus b
  have hp : ContinuousOn (fun u ↦ ex31iiP u (ex31iiVPlus b u)) (Set.Ioi 0) := by
    dsimp [ex31iiP]
    exact (((continuousOn_id.mul (hv.pow 2)).add ((continuousOn_id.pow 2).mul hv)).sub hv).sub
      continuousOn_const
  exact (hp.pow 2).add ((continuousOn_id.pow 3).mul (hv.pow 2))

private lemma exists_pos_sol_of_ivt {a b uL uR : ℝ} (huL : 0 < uL) (huLR : uL ≤ uR)
    (hdisc : ∀ w ∈ Set.Icc uL uR, 0 ≤ ex31iiDisc b w)
    (hR : ex31iiPhi b uR ≤ a) (hL : a ≤ ex31iiPhi b uL) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 = a ∧ ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 = b := by
  have hcont : ContinuousOn (ex31iiPhi b) (Set.Icc uL uR) :=
    (continuousOn_ex31iiPhi b).mono fun w hw ↦ lt_of_lt_of_le huL hw.1
  obtain ⟨u, hu_mem, hua⟩ := intermediate_value_Icc' huLR hcont ⟨hR, hL⟩
  have hu_pos : 0 < u := lt_of_lt_of_le huL hu_mem.1
  exact ⟨u, ex31iiVPlus b u, hu_pos.le, (ex31iiVPlus_pos hu_pos).le, hua,
    ex31iiQ_vPlus_eq hu_pos (hdisc u hu_mem)⟩

private lemma exists_Ioc_le_ex31iiPhi {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    ∃ u ∈ Set.Ioc 0 R, a ≤ ex31iiPhi b u := by
  let uv : ℝ → ℝ := fun u ↦ (ex31iiB u + √(ex31iiDisc b u)) / ex31iiD u
  have huv_cont : Continuous uv :=
    (continuous_ex31iiB.add (Real.continuous_sqrt.comp (continuous_ex31iiDisc b))).div
      continuous_ex31iiD fun u ↦ (ex31iiD_pos u).ne'
  have huv0 : uv 0 = 1 + √b := by simp [uv, ex31iiB, ex31iiD, ex31iiDisc]
  have huv_tend : Tendsto uv (𝓝[>] 0) (𝓝 (1 + √b)) :=
    huv0 ▸ tendsto_nhdsWithin_of_tendsto_nhds huv_cont.continuousAt.tendsto
  have hv_tend : Tendsto (fun u ↦ u⁻¹ * uv u) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_pos (by positivity) huv_tend
  have hfac_tend : Tendsto (fun u ↦ uv u + u ^ 2 - 1) (𝓝[>] 0) (𝓝 √b) := by
    rw [show √b = (1 + √b) + (0 : ℝ) ^ 2 - 1 by ring]
    exact (huv_tend.add (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.pow 2).continuousAt.tendsto)).sub tendsto_const_nhds
  have hp_aux : Tendsto (fun u ↦ (u⁻¹ * uv u) * (uv u + u ^ 2 - 1) - 1) (𝓝[>] 0) atTop :=
    (hv_tend.atTop_mul_pos (Real.sqrt_pos.mpr hb) hfac_tend).atTop_add tendsto_const_nhds
  have hp_tend : Tendsto (fun u ↦ ex31iiP u (ex31iiVPlus b u)) (𝓝[>] 0) atTop := by
    refine hp_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hne : u ≠ 0 := hu.ne'
    have huv_eq : u * ex31iiVPlus b u = uv u := by dsimp [ex31iiVPlus, uv]; field_simp
    have hv_eq : ex31iiVPlus b u = u⁻¹ * uv u := by rw [← huv_eq, inv_mul_cancel_left₀ hne]
    calc (u⁻¹ * uv u) * (uv u + u ^ 2 - 1) - 1
        = ex31iiVPlus b u * (u * ex31iiVPlus b u + u ^ 2 - 1) - 1 := by rw [← hv_eq, huv_eq]
      _ = ex31iiP u (ex31iiVPlus b u) := by dsimp [ex31iiP]; ring
  have hev0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hev1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), √a + 1 ≤ ex31iiP u (ex31iiVPlus b u) :=
    hp_tend.eventually (eventually_ge_atTop (√a + 1))
  have hev2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < R := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  obtain ⟨u, ⟨hu_pos, hu_lt⟩, hpu⟩ := ((hev0.and hev2).and hev1).exists
  refine ⟨u, ⟨hu_pos, hu_lt.le⟩, ?_⟩
  dsimp [ex31iiPhi]
  nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a,
    (by positivity : 0 ≤ u ^ 3 * ex31iiVPlus b u ^ 2)]

private lemma exists_ge_ex31iiPhi_le {a b L : ℝ} (ha : 0 < a) :
    ∃ u : ℝ, L ≤ u ∧ ex31iiPhi b u ≤ a := by
  let numB : ℝ → ℝ := fun w ↦ (1 + w) * (1 + w ^ 2)
  let discInf : ℝ → ℝ := fun w ↦
    b * (w ^ 2 + 2 * w ^ 4 + w ^ 5 + w ^ 6) - w ^ 3 * (1 + w) ^ 2
  let denD : ℝ → ℝ := fun w ↦ 1 + 2 * w ^ 2 + w ^ 3 + w ^ 4
  let F : ℝ → ℝ := fun w ↦ (numB w + √(discInf w)) / denD w
  have hF_contAt : ContinuousAt F 0 := by
    have h1 : Continuous numB := by dsimp [numB]; fun_prop
    have h2 : Continuous discInf := by dsimp [discInf]; fun_prop
    have hden : Continuous denD := by dsimp [denD]; fun_prop
    exact (h1.add (Real.continuous_sqrt.comp h2)).continuousAt.div
      hden.continuousAt (by norm_num [denD])
  have hF0 : F 0 = 1 := by norm_num [F, numB, discInf, denD]
  have hF_tend : Tendsto (fun u : ℝ ↦ F u⁻¹) atTop (𝓝 1) :=
    hF0 ▸ hF_contAt.tendsto.comp tendsto_inv_atTop_zero
  let g : ℝ → ℝ := fun u ↦ u ^ 2 * ex31iiVPlus b u
  have hg_tend : Tendsto g atTop (𝓝 1) := by
    refine hF_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hne : u ≠ 0 := hu.ne'
    have hB_eq : (u⁻¹) ^ 3 * ex31iiB u = numB u⁻¹ := by dsimp [ex31iiB, numB]; field_simp
    have hD_eq : (u⁻¹) ^ 4 * ex31iiD u = denD u⁻¹ := by dsimp [ex31iiD, denD]; field_simp
    have hDisc_eq : discInf u⁻¹ = ((u⁻¹) ^ 3) ^ 2 * ex31iiDisc b u := by
      dsimp [discInf, ex31iiDisc, ex31iiD]; field_simp
    have hS_eq : √(discInf u⁻¹) = (u⁻¹) ^ 3 * √(ex31iiDisc b u) := by
      rw [hDisc_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    dsimp [F, g, ex31iiVPlus]
    rw [← hB_eq, ← hD_eq, hS_eq]
    have hD_ne : ex31iiD u ≠ 0 := (ex31iiD_pos u).ne'
    field_simp
  let G : ℝ → ℝ := fun u ↦
    (g u ^ 2 * (u⁻¹) ^ 3 + g u - g u * (u⁻¹) ^ 2 - 1) ^ 2 + g u ^ 2 * u⁻¹
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ((1 : ℝ) ^ 2 * 0 ^ 3 + 1 - 1 * 0 ^ 2 - 1) ^ 2 + (1 : ℝ) ^ 2 * 0 by norm_num]
    exact (((((hg_tend.pow 2).mul (hinv.pow 3)).add hg_tend).sub
      (hg_tend.mul (hinv.pow 2))).sub tendsto_const_nhds).pow 2 |>.add ((hg_tend.pow 2).mul hinv)
  have hPhi_tend : Tendsto (ex31iiPhi b) atTop (𝓝 0) := by
    refine hG_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hne : u ≠ 0 := hu.ne'
    have hv_eq : ex31iiVPlus b u = g u * (u⁻¹) ^ 2 := by dsimp [g]; field_simp
    dsimp [G, ex31iiPhi, ex31iiP]; rw [hv_eq]; field_simp
  obtain ⟨u, huL, hua⟩ :=
    ((eventually_ge_atTop L).and (hPhi_tend.eventually (Iio_mem_nhds ha))).exists
  exact ⟨u, huL, hua.le⟩

private lemma exists_pos_sol_case_ge_one {a b : ℝ} (ha : 0 < a) (hb1 : 1 ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 = a ∧ ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 = b := by
  have hb : 0 < b := by linarith
  have hdisc_all : ∀ w : ℝ, 0 ≤ ex31iiDisc b w := fun w ↦ by
    have hD : 0 < ex31iiD w := ex31iiD_pos w
    have h1 : 0 < ex31iiD w - w * (w + 1) ^ 2 := by
      dsimp [ex31iiD]; nlinarith [sq_nonneg (1 / 2 * w ^ 2 - w), sq_nonneg (w ^ 2 - 2 / 3)]
    dsimp [ex31iiDisc]; nlinarith
  obtain ⟨uR, huR1, hPhiR⟩ := exists_ge_ex31iiPhi_le (b := b) (L := 1) ha
  obtain ⟨uL, ⟨huL_pos, huLR⟩, hPhiL⟩ := exists_Ioc_le_ex31iiPhi ha hb (by linarith : 0 < uR)
  exact exists_pos_sol_of_ivt huL_pos huLR (fun w _ ↦ hdisc_all w) hPhiR hPhiL

private lemma exists_pos_sol_case_le_b {a b : ℝ} (ha : 0 < a) (hb1 : b < 1) (hab : a ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 = a ∧ ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 = b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let hq : ℝ → ℝ := fun u ↦ u * (u + 1) ^ 2 / (u ^ 2 + 1) ^ 2
  let vq : ℝ → ℝ := fun u ↦ (u + 1) / (u * (u ^ 2 + 1))
  have hq_cont : Continuous hq := by
    exact (by fun_prop : Continuous fun u : ℝ ↦ u * (u + 1) ^ 2).div
      (by fun_prop : Continuous fun u : ℝ ↦ (u ^ 2 + 1) ^ 2) fun u ↦ by positivity
  have hq1 : hq 1 = 1 := by norm_num [hq]
  have hq_tend : Tendsto hq atTop (𝓝 0) := by
    let hqInf : ℝ → ℝ := fun w ↦ w * (1 + w) ^ 2 / (1 + w ^ 2) ^ 2
    have hcontAt : ContinuousAt hqInf 0 :=
      (by fun_prop : Continuous fun w : ℝ ↦ w * (1 + w) ^ 2).continuousAt.div
        (by fun_prop : Continuous fun w : ℝ ↦ (1 + w ^ 2) ^ 2).continuousAt (by norm_num)
    have h0 : hqInf 0 = 0 := by norm_num [hqInf]
    refine (h0 ▸ hcontAt.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hne : u ≠ 0 := hu.ne'; dsimp [hqInf, hq]; field_simp
  obtain ⟨M, h1M, hMb⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hq_tend.eventually (Iio_mem_nhds hb))).exists
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ :=
    intermediate_value_Icc' h1M hq_cont.continuousOn ⟨hMb.le, hb1.le.trans_eq hq1.symm⟩
  have huStar1 : 1 ≤ uStar := huStar_mem.1
  have huStar_pos : 0 < uStar := by linarith
  have hne : uStar ≠ 0 := huStar_pos.ne'
  have hdisc_ge : ∀ w : ℝ, uStar ≤ w → 0 ≤ ex31iiDisc b w := fun w hw ↦ by
    let s : ℝ := uStar - 1; let d : ℝ := w - uStar
    have hs : 0 ≤ s := sub_nonneg.mpr huStar1
    have hd : 0 ≤ d := sub_nonneg.mpr hw
    have hmul : (uStar ^ 2 + 1) ^ 2 * ex31iiDisc b w =
        uStar * (uStar + 1) ^ 2 * ex31iiD w - w * (w + 1) ^ 2 * (uStar ^ 2 + 1) ^ 2 := by
      rw [← huStar_eq]; dsimp [hq, ex31iiDisc]; field_simp
    have hpoly : uStar * (uStar + 1) ^ 2 * ex31iiD w - w * (w + 1) ^ 2 * (uStar ^ 2 + 1) ^ 2 =
        d ^ 4 * s ^ 3 + 5 * d ^ 4 * s ^ 2 + 8 * d ^ 4 * s + 4 * d ^ 4 +
        3 * d ^ 3 * s ^ 4 + 20 * d ^ 3 * s ^ 3 + 44 * d ^ 3 * s ^ 2 + 40 * d ^ 3 * s +
        12 * d ^ 3 + 3 * d ^ 2 * s ^ 5 + 25 * d ^ 2 * s ^ 4 + 72 * d ^ 2 * s ^ 3 +
        96 * d ^ 2 * s ^ 2 + 60 * d ^ 2 * s + 12 * d ^ 2 + d * s ^ 6 + 10 * d * s ^ 5 +
        36 * d * s ^ 4 + 65 * d * s ^ 3 + 65 * d * s ^ 2 + 32 * d * s + 4 * d +
        s ^ 4 + 6 * s ^ 3 + 13 * s ^ 2 + 12 * s + 4 := by
      rw [show uStar = s + 1 by ring, show w = s + 1 + d by dsimp [s, d]; ring]
      dsimp [ex31iiD]; ring
    have hpos_rhs : 0 < (uStar ^ 2 + 1) ^ 2 * ex31iiDisc b w := by rw [hmul, hpoly]; positivity
    nlinarith [(by positivity : 0 < (uStar ^ 2 + 1) ^ 2)]
  have hQ_zero : ex31iiQ uStar (vq uStar) = 0 := by dsimp [ex31iiQ, vq]; field_simp; ring
  have hterm_b : uStar ^ 3 * vq uStar ^ 2 = b := by rw [← huStar_eq]; dsimp [vq, hq]; field_simp
  have hlin_pos : 0 ≤ uStar * ex31iiD uStar * vq uStar - ex31iiB uStar := by
    rw [show uStar * ex31iiD uStar * vq uStar - ex31iiB uStar =
      uStar * (uStar + 1) / (uStar ^ 2 + 1) by dsimp [ex31iiD, vq, ex31iiB]; field_simp; ring]
    positivity
  have hdisc_sq : ex31iiDisc b uStar = (uStar * ex31iiD uStar * vq uStar - ex31iiB uStar) ^ 2 := by
    have hquad := ex31ii_quad_id b uStar (vq uStar)
    rw [hQ_zero, zero_pow (by decide), zero_add, hterm_b, sub_self, mul_zero] at hquad; linarith
  have hvPlus_eq : ex31iiVPlus b uStar = vq uStar := by
    have hsqrt : √(ex31iiDisc b uStar) = uStar * ex31iiD uStar * vq uStar - ex31iiB uStar := by
      rw [hdisc_sq, Real.sqrt_sq hlin_pos]
    have hD_ne : ex31iiD uStar ≠ 0 := (ex31iiD_pos uStar).ne'
    dsimp [ex31iiVPlus]; rw [hsqrt, add_sub_cancel]; field_simp
  have hPhi_ge : a ≤ ex31iiPhi b uStar := by
    dsimp [ex31iiPhi]; rw [hvPlus_eq, hterm_b]; nlinarith [sq_nonneg (ex31iiP uStar (vq uStar))]
  obtain ⟨uR, huStarR, hPhiR⟩ := exists_ge_ex31iiPhi_le (b := b) (L := uStar) ha
  exact exists_pos_sol_of_ivt huStar_pos huStarR (fun w hw ↦ hdisc_ge w hw.1) hPhiR hPhi_ge

private lemma exists_pos_sol_case_ge_b {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (hba : b ≤ a) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 = a ∧ ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 = b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let rad : ℝ → ℝ := fun u ↦ (u ^ 2 - 1) ^ 2 + 4 * u
  let uv0 : ℝ → ℝ := fun u ↦ (1 - u ^ 2 + √(rad u)) / 2
  let v0 : ℝ → ℝ := fun u ↦ uv0 u / u
  let PsiExt : ℝ → ℝ := fun u ↦ ((u ^ 2 + 1) * uv0 u - u - 1) ^ 2 + u * uv0 u ^ 2
  have hPsi_cont : Continuous PsiExt := by
    have hrad : Continuous rad := by dsimp [rad]; fun_prop
    have huv0 : Continuous uv0 := ((continuous_const.sub (continuous_id.pow 2)).add
      (Real.continuous_sqrt.comp hrad)).div_const 2
    dsimp [PsiExt]
    exact (((((continuous_id.pow 2).add continuous_const).mul huv0).sub continuous_id).sub
      continuous_const).pow 2 |>.add (continuous_id.mul (huv0.pow 2))
  have hPsi0 : PsiExt 0 = 0 := by norm_num [PsiExt, uv0, rad]
  have hs4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPsi1 : PsiExt 1 = 1 := by norm_num [PsiExt, uv0, rad, hs4]
  obtain ⟨u0, hu0_mem, hu0_eq⟩ := intermediate_value_Icc zero_le_one hPsi_cont.continuousOn
    ⟨hb.le.trans_eq' hPsi0.symm, hb1.le.trans_eq hPsi1.symm⟩
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ by rw [h0, hPsi0] at hu0_eq; linarith
  have hu0_pos : 0 < u0 := lt_of_le_of_ne hu0_mem.1 hu0_ne.symm
  have hu0_le1 : u0 ≤ 1 := hu0_mem.2
  have hrad_pos : 0 < rad u0 := by dsimp [rad]; positivity
  have hP_zero : ex31iiP u0 (v0 u0) = 0 := by
    have hid : 4 * u0 * ex31iiP u0 (v0 u0) =
        (2 * u0 * v0 u0 + u0 ^ 2 - 1) ^ 2 - rad u0 := by dsimp [ex31iiP, rad]; ring
    have hlin : 2 * u0 * v0 u0 + u0 ^ 2 - 1 = √(rad u0) := by
      dsimp [v0, uv0]; field_simp [hu0_ne]; ring
    rw [hlin, Real.sq_sqrt hrad_pos.le, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left (by positivity)
  have hPsi_v0 : ex31iiQ u0 (v0 u0) ^ 2 + u0 ^ 3 * v0 u0 ^ 2 = b := by
    rw [← hu0_eq]; dsimp [PsiExt, ex31iiQ, v0]; field_simp [hu0_ne]
  have hlin_pos : 0 < u0 * ex31iiD u0 * v0 u0 - ex31iiB u0 := by
    let L : ℝ := ex31iiD u0 * √(rad u0); let R : ℝ := 2 * ex31iiB u0 - (1 - u0 ^ 2) * ex31iiD u0
    have h2 : 2 * (u0 * ex31iiD u0 * v0 u0 - ex31iiB u0) = L - R := by
      dsimp [L, R, v0, uv0]; field_simp [hu0_ne]; ring
    have hL_nonneg : 0 ≤ L := mul_nonneg (ex31iiD_pos u0).le (Real.sqrt_nonneg _)
    let t : ℝ := 1 - u0
    have ht : 0 ≤ t := sub_nonneg.mpr hu0_le1
    have hdiff : L ^ 2 - R ^ 2 =
        4 * u0 * (u0 ^ 4 * t * (1 + u0 + u0 ^ 2) + 2 * u0 ^ 6 + 2 * u0 ^ 4 + u0 ^ 3 +
          2 * u0 ^ 2 * t * (1 + u0 + u0 ^ 2) + u0 ^ 2 + 2 * u0 + 1) := by
      dsimp [L, R]; rw [mul_pow, Real.sq_sqrt hrad_pos.le]; dsimp [ex31iiD, ex31iiB, rad, t]; ring
    have hpos : 0 < L ^ 2 - R ^ 2 := by rw [hdiff]; positivity
    nlinarith
  have hdisc_u0_eq : ex31iiDisc b u0 = (u0 * ex31iiD u0 * v0 u0 - ex31iiB u0) ^ 2 := by
    have hquad := ex31ii_quad_id b u0 (v0 u0)
    rw [hPsi_v0, sub_self, mul_zero] at hquad; linarith
  have hdisc_u0_pos : 0 < ex31iiDisc b u0 := hdisc_u0_eq ▸ sq_pos_of_pos hlin_pos
  have hvPlus_u0 : ex31iiVPlus b u0 = v0 u0 := by
    have hsqrt : √(ex31iiDisc b u0) = u0 * ex31iiD u0 * v0 u0 - ex31iiB u0 := by
      rw [hdisc_u0_eq, Real.sqrt_sq hlin_pos.le]
    have hD_ne : ex31iiD u0 ≠ 0 := (ex31iiD_pos u0).ne'
    dsimp [ex31iiVPlus]; rw [hsqrt, add_sub_cancel]; field_simp
  have hPhi_u0 : ex31iiPhi b u0 ≤ a := by
    dsimp [ex31iiPhi]; rw [hvPlus_u0, hP_zero, zero_pow (by decide), zero_add]
    nlinarith [sq_nonneg (ex31iiQ u0 (v0 u0))]
  have hdisc_le : ∀ w : ℝ, 0 < w → w ≤ u0 → 0 ≤ ex31iiDisc b w := fun w hw_pos hwu0 ↦ by
    let d : ℝ := u0 - w; let tb : ℝ := 1 - b; let tu : ℝ := 1 - u0; let tw : ℝ := 1 - w
    have hd : 0 ≤ d := sub_nonneg.mpr hwu0; have htb : 0 ≤ tb := sub_nonneg.mpr hb1.le
    have htu : 0 ≤ tu := sub_nonneg.mpr hu0_le1; have htw : 0 ≤ tw := by linarith
    have hid : u0 * ex31iiDisc b w - w * ex31iiDisc b u0 =
        d * (tb * u0 * w * (u0 + w + 2) +
          b * ((tu + u0 * tw) * (1 + u0 * w) + u0 ^ 2 * w * tu + u0 * w ^ 2 * tw)) := by
      dsimp [d, tb, tu, tw, ex31iiDisc, ex31iiD]; ring
    have hge : 0 ≤ u0 * ex31iiDisc b w - w * ex31iiDisc b u0 := by rw [hid]; positivity
    nlinarith [mul_pos hw_pos hdisc_u0_pos]
  obtain ⟨uL, ⟨huL_pos, huL_le⟩, hPhiL⟩ := exists_Ioc_le_ex31iiPhi ha hb hu0_pos
  exact exists_pos_sol_of_ivt huL_pos huL_le
    (fun w hw ↦ hdisc_le w (lt_of_lt_of_le huL_pos hw.1) hw.2) hPhi_u0 hPhiL

/-- Open-quadrant image characterization:
$f(\mathbb{R}^2) = \{(t_1, t_2) \in \mathbb{R}^2 \mid t_1 > 0, t_2 > 0\}$. -/
theorem range_example31iiMap :
    Set.range example31iiMap = {t : EuclideanSpace ℝ (Fin 2) | 0 < t 0 ∧ 0 < t 1} := by
  ext t; constructor
  · rintro ⟨x, rfl⟩
    have h0 : example31iiMap x 0 =
        ex31iiP (x 0 ^ 2) (x 1 ^ 2) ^ 2 + (x 0 ^ 2) ^ 3 * (x 1 ^ 2) ^ 2 := by
      change (x 0 ^ 2 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 2 - x 1 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4 = _
      dsimp [ex31iiP]; ring
    have h1 : example31iiMap x 1 =
        ex31iiQ (x 0 ^ 2) (x 1 ^ 2) ^ 2 + (x 0 ^ 2) ^ 3 * (x 1 ^ 2) ^ 2 := by
      change (x 0 ^ 6 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 - x 0 ^ 2 - 1) ^ 2 + x 0 ^ 6 * x 1 ^ 4 = _
      dsimp [ex31iiQ]; ring
    exact ⟨h0 ▸ ex31ii_first_pos (sq_nonneg _) (sq_nonneg _),
      h1 ▸ ex31ii_second_pos (sq_nonneg _) (sq_nonneg _)⟩
  · rintro ⟨ht0, ht1⟩
    obtain ⟨u, v, hu, hv, hp, hq⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
        ex31iiP u v ^ 2 + u ^ 3 * v ^ 2 = t 0 ∧ ex31iiQ u v ^ 2 + u ^ 3 * v ^ 2 = t 1 := by
      rcases le_or_gt 1 (t 1) with hb1 | hb1
      · exact exists_pos_sol_case_ge_one ht0 hb1
      · rcases le_total (t 0) (t 1) with hab | hba
        · exact exists_pos_sol_case_le_b ht0 hb1 hab
        · exact exists_pos_sol_case_ge_b ht1 hb1 hba
    refine ⟨WithLp.toLp 2 ![√u, √v], ?_⟩
    have husq : √u ^ 2 = u := Real.sq_sqrt hu; have hvsq : √v ^ 2 = v := Real.sq_sqrt hv
    have h4u : √u ^ 4 = u ^ 2 := by rw [show √u ^ 4 = (√u ^ 2) ^ 2 by ring, husq]
    have h6u : √u ^ 6 = u ^ 3 := by rw [show √u ^ 6 = (√u ^ 2) ^ 3 by ring, husq]
    have h4v : √v ^ 4 = v ^ 2 := by rw [show √v ^ 4 = (√v ^ 2) ^ 2 by ring, hvsq]
    ext i; fin_cases i
    · change (√u ^ 2 * √v ^ 4 + √u ^ 4 * √v ^ 2 - √v ^ 2 - 1) ^ 2 + √u ^ 6 * √v ^ 4 = t 0
      rw [husq, hvsq, h4u, h6u, h4v, ← hp]; dsimp [ex31iiP]
    · change (√u ^ 6 * √v ^ 2 + √u ^ 2 * √v ^ 2 - √u ^ 2 - 1) ^ 2 + √u ^ 6 * √v ^ 4 = t 1
      rw [husq, hvsq, h6u, h4v, ← hq]; dsimp [ex31iiQ]

/-- Openness of the image $f(\mathbb{R}^2)$ in $\mathbb{R}^2$. -/
theorem isOpen_range_example31iiMap : IsOpen (Set.range example31iiMap) := by
  rw [range_example31iiMap]
  exact (isOpen_lt continuous_const (coordCLM 2 0).continuous).inter
    (isOpen_lt continuous_const (coordCLM 2 1).continuous)

private lemma closure_range_example31iiMap :
    _root_.closure (Set.range example31iiMap) =
      {t : EuclideanSpace ℝ (Fin 2) | 0 ≤ t 0 ∧ 0 ≤ t 1} := by
  rw [range_example31iiMap]
  refine Subset.antisymm (((isClosed_le continuous_const (coordCLM 2 0).continuous).inter
    (isClosed_le continuous_const (coordCLM 2 1).continuous)).closure_subset_iff.mpr
    fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩) ?_
  rintro t ⟨ht0, ht1⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0 + ε / 3, t 1 + ε / 3]
  refine ⟨s, ⟨by change 0 < t 0 + ε / 3; linarith, by change 0 < t 1 + ε / 3; linarith⟩, ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hs0 : s 0 = t 0 + ε / 3 := rfl; have hs1 : s 1 = t 1 + ε / 3 := rfl
  rw [hs0, hs1, Real.dist_eq, Real.dist_eq, show t 0 - (t 0 + ε / 3) = -(ε / 3) by ring,
    show t 1 - (t 1 + ε / 3) = -(ε / 3) by ring, abs_neg, abs_of_pos (by positivity : 0 < ε / 3)]
  have hsq : (ε / 3) ^ 2 + (ε / 3) ^ 2 < ε ^ 2 := by nlinarith
  exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hε.le)

/-- Exact Pareto value set for `example31iiMap`:
$\mathrm{val}(\mathrm{VP}) = \mathrm{val}^w(\mathrm{VP}) = \{(t_1, t_2) \in \mathbb{R}^2 \mid
t_1 t_2 = 0, t_1 \ge 0, t_2 \ge 0\} \ne \emptyset$. -/
theorem paretoValues_example31iiMap :
    paretoValues example31iiMap =
      {t : EuclideanSpace ℝ (Fin 2) | t 0 * t 1 = 0 ∧ 0 ≤ t 0 ∧ 0 ≤ t 1} := by
  ext t; rw [mem_paretoValues_iff_euclidLE, closure_range_example31iiMap]; constructor
  · rintro ⟨⟨ht0, ht1⟩, hmin⟩
    refine ⟨?_, ht0, ht1⟩; by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨h0ne, h1ne⟩
    have h0pos : 0 < t 0 := lt_of_le_of_ne ht0 h0ne.symm
    have h1pos : 0 < t 1 := lt_of_le_of_ne ht1 h1ne.symm
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0 / 2, t 1 / 2]
    obtain ⟨x, hx⟩ : u ∈ Set.range example31iiMap := by
      rw [range_example31iiMap]
      exact ⟨by change 0 < t 0 / 2; linarith, by change 0 < t 1 / 2; linarith⟩
    have hfx := hmin x fun i ↦ by
      rw [hx]; fin_cases i
      · change t 0 / 2 ≤ t 0; linarith
      · change t 1 / 2 ≤ t 1; linarith
    have h0eq : (example31iiMap x) 0 = t 0 := congrArg (fun v ↦ v 0) hfx
    rw [hx] at h0eq
    change t 0 / 2 = t 0 at h0eq
    linarith
  · rintro ⟨ht01, ht0, ht1⟩
    refine ⟨⟨ht0, ht1⟩, fun x hle ↦ ?_⟩
    obtain ⟨hx0, hx1⟩ : example31iiMap x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < y 1} :=
      range_example31iiMap ▸ ⟨x, rfl⟩
    exfalso; nlinarith [hle 0, hle 1]

theorem weakParetoValues_example31iiMap :
    weakParetoValues example31iiMap =
      {t : EuclideanSpace ℝ (Fin 2) | t 0 * t 1 = 0 ∧ 0 ≤ t 0 ∧ 0 ≤ t 1} := by
  refine Subset.antisymm (fun t ht ↦ ?_) fun t ht ↦
    paretoValues_subset_weakParetoValues (by decide) example31iiMap
      (paretoValues_example31iiMap ▸ ht)
  rw [mem_weakParetoValues_iff_forall_lt, closure_range_example31iiMap] at ht
  obtain ⟨⟨ht0, ht1⟩, hmin⟩ := ht
  refine ⟨?_, ht0, ht1⟩; by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨h0ne, h1ne⟩
  have h0pos : 0 < t 0 := lt_of_le_of_ne ht0 h0ne.symm
  have h1pos : 0 < t 1 := lt_of_le_of_ne ht1 h1ne.symm
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0 / 2, t 1 / 2]
  obtain ⟨x, hx⟩ : u ∈ Set.range example31iiMap := by
    rw [range_example31iiMap]
    exact ⟨by change 0 < t 0 / 2; linarith, by change 0 < t 1 / 2; linarith⟩
  refine hmin x fun i ↦ ?_
  rw [hx]; fin_cases i
  · change t 0 / 2 < t 0; linarith
  · change t 1 / 2 < t 1; linarith

theorem nonempty_paretoValues_example31iiMap : (paretoValues example31iiMap).Nonempty :=
  ⟨0, by rw [paretoValues_example31iiMap]; simp⟩

theorem paretoValues_example31iiMap_inter_range :
    paretoValues example31iiMap ∩ Set.range example31iiMap = ∅ := by
  rw [paretoValues_example31iiMap, range_example31iiMap, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht01, _, _⟩, ht0, ht1⟩
  change 0 < t 0 at ht0; change 0 < t 1 at ht1; nlinarith

theorem weakParetoValues_example31iiMap_inter_range :
    weakParetoValues example31iiMap ∩ Set.range example31iiMap = ∅ := by
  rw [weakParetoValues_example31iiMap, ← paretoValues_example31iiMap]
  exact paretoValues_example31iiMap_inter_range

theorem paretoSolutions_example31iiMap : paretoSolutions example31iiMap = ∅ := by
  rw [paretoSolutions_eq_preimage, eq_empty_iff_forall_notMem]
  intro x hx
  have h : example31iiMap x ∈ paretoValues example31iiMap ∩ Set.range example31iiMap := ⟨hx, x, rfl⟩
  rwa [paretoValues_example31iiMap_inter_range] at h

theorem weakParetoSolutions_example31iiMap : weakParetoSolutions example31iiMap = ∅ := by
  rw [weakParetoSolutions_eq_preimage, eq_empty_iff_forall_notMem]
  intro x hx
  have h :
      example31iiMap x ∈ weakParetoValues example31iiMap ∩ Set.range example31iiMap := ⟨hx, x, rfl⟩
  rwa [weakParetoValues_example31iiMap_inter_range] at h

/-! #### Remark 3.2: Semi-Algebraicity and Connected Components of Pareto Sets -/

private lemma isEuclidProdSemialgebraic_setOf_euclidLE_flip :
    IsEuclidProdSemialgebraic {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      euclidLE p.2 p.1} := by
  rw [isEuclidProdSemialgebraic_iff_sum]
  convert TauCeti.IsSemialgebraic.iInter fun i : Fin m ↦
    TauCeti.isSemialgebraic_eval_le (X (Sum.inr i))
      (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m) ℝ) using 1
  ext w; simp

private lemma isEuclidProdSemialgebraic_setOf_forall_lt_flip :
    IsEuclidProdSemialgebraic {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      ∀ i, p.2 i < p.1 i} := by
  rw [isEuclidProdSemialgebraic_iff_sum]
  convert TauCeti.IsSemialgebraic.iInter fun i : Fin m ↦
    TauCeti.isSemialgebraic_eval_lt (X (Sum.inr i))
      (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m) ℝ) using 1
  ext w; simp

private lemma isEuclidProdSemialgebraic_setOf_ne :
    IsEuclidProdSemialgebraic {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      p.2 ≠ p.1} := by
  have heq : {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) | p.2 ≠ p.1} =
      ({p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) | p.2 = p.1})ᶜ := by
    ext p; simp
  rw [heq]
  have hcomp : IsEuclidProdSemialgebraic
      {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) | p.2 = p.1} := by
    rw [isEuclidProdSemialgebraic_iff_sum]
    convert TauCeti.IsSemialgebraic.iInter fun i : Fin m ↦
      TauCeti.isSemialgebraic_eval_eq (X (Sum.inr i))
        (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m) ℝ) using 1
    ext w
    simp [WithLp.ext_iff, funext_iff, eq_comm]
  rw [isEuclidProdSemialgebraic_iff_sum] at hcomp ⊢
  have hpre : {w : Fin m ⊕ Fin m → ℝ |
      (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)) ∈
        ({p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) | p.2 = p.1})ᶜ} =
      ({w : Fin m ⊕ Fin m → ℝ |
        (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)) ∈
          {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) | p.2 = p.1}})ᶜ := rfl
  rw [hpre]
  exact hcomp.compl

private lemma isEuclidProdSemialgebraic_inter {k l : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))}
    (h₁ : IsEuclidProdSemialgebraic C₁) (h₂ : IsEuclidProdSemialgebraic C₂) :
    IsEuclidProdSemialgebraic (C₁ ∩ C₂) :=
  h₁.inter h₂

/-- For any semi-algebraic map $f \colon \mathbb{R}^n \to \mathbb{R}^m$
(without assuming continuity), $\mathrm{val}(\mathrm{VP})$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_paretoValues
    (hf : IsEuclidSemialgebraicMap f) : IsEuclidSemialgebraic (paretoValues f) := by
  let R : Set (EuclideanSpace ℝ (Fin m)) := Set.range f
  have hR : IsEuclidSemialgebraic R := by
    rw [show R = f '' Set.univ by simp [R]]
    exact hf.isEuclidSemialgebraic_image isEuclidSemialgebraic_univ
  let Rcl : Set (EuclideanSpace ℝ (Fin m)) := _root_.closure R
  have hRcl : IsEuclidSemialgebraic Rcl := hR.closure
  let C : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    {p | euclidLE p.2 p.1} ∩ {p | p.2 ≠ p.1}
  have hC : IsEuclidProdSemialgebraic C :=
    isEuclidProdSemialgebraic_inter isEuclidProdSemialgebraic_setOf_euclidLE_flip
      isEuclidProdSemialgebraic_setOf_ne
  let bad : Set (EuclideanSpace ℝ (Fin m)) := {t ∈ Rcl | ∃ y ∈ R, (t, y) ∈ C}
  have hbad : IsEuclidSemialgebraic bad := isEuclidSemialgebraic_setOf_exists hRcl hR hC
  have heq : paretoValues f = Rcl \ bad := by
    ext t
    rw [mem_paretoValues_iff_euclidLE]
    simp only [bad, R, Rcl, C, Set.mem_sdiff, mem_ofPred_eq, mem_inter_iff, mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨htcl, hmin⟩
      exact ⟨htcl, fun ⟨_, x, hle, hne⟩ ↦ hne (hmin x hle)⟩
    · rintro ⟨htcl, hnot⟩
      refine ⟨htcl, fun x hle ↦ by_contra fun hne ↦ hnot ⟨htcl, x, hle, hne⟩⟩
  rw [heq]
  exact hRcl.sdiff hbad

/-- For any semi-algebraic map $f \colon \mathbb{R}^n \to \mathbb{R}^m$
(without assuming continuity), $\mathrm{val}^w(\mathrm{VP})$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_weakParetoValues
    (hf : IsEuclidSemialgebraicMap f) : IsEuclidSemialgebraic (weakParetoValues f) := by
  let R : Set (EuclideanSpace ℝ (Fin m)) := Set.range f
  have hR : IsEuclidSemialgebraic R := by
    rw [show R = f '' Set.univ by simp [R]]
    exact hf.isEuclidSemialgebraic_image isEuclidSemialgebraic_univ
  let Rcl : Set (EuclideanSpace ℝ (Fin m)) := _root_.closure R
  have hRcl : IsEuclidSemialgebraic Rcl := hR.closure
  let bad : Set (EuclideanSpace ℝ (Fin m)) :=
    {t ∈ Rcl | ∃ y ∈ R, (t, y) ∈ {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
      ∀ i, p.2 i < p.1 i}}
  have hbad : IsEuclidSemialgebraic bad :=
    isEuclidSemialgebraic_setOf_exists hRcl hR isEuclidProdSemialgebraic_setOf_forall_lt_flip
  have heq : weakParetoValues f = Rcl \ bad := by
    ext t
    rw [mem_weakParetoValues_iff_forall_lt]
    simp only [bad, R, Rcl, Set.mem_sdiff, mem_ofPred_eq, mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨htcl, hmin⟩ ↦ ⟨htcl, fun ⟨_, x, hlt⟩ ↦ hmin x hlt⟩,
      fun ⟨htcl, hnot⟩ ↦ ⟨htcl, fun x hlt ↦ hnot ⟨htcl, x, hlt⟩⟩⟩
  rw [heq]
  exact hRcl.sdiff hbad

/-- For any semi-algebraic map $f \colon \mathbb{R}^n \to \mathbb{R}^m$,
$\mathrm{sol}(\mathrm{VP})$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_paretoSolutions
    (hf : IsEuclidSemialgebraicMap f) : IsEuclidSemialgebraic (paretoSolutions f) := by
  rw [paretoSolutions_eq_preimage]
  exact hf.isEuclidSemialgebraic_preimage hf.isEuclidSemialgebraic_paretoValues

/-- For any semi-algebraic map $f \colon \mathbb{R}^n \to \mathbb{R}^m$,
$\mathrm{sol}^w(\mathrm{VP})$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_weakParetoSolutions
    (hf : IsEuclidSemialgebraicMap f) : IsEuclidSemialgebraic (weakParetoSolutions f) := by
  rw [weakParetoSolutions_eq_preimage]
  exact hf.isEuclidSemialgebraic_preimage hf.isEuclidSemialgebraic_weakParetoValues

theorem IsEuclidSemialgebraicMap.finite_connectedComponents_paretoValues
    (hf : IsEuclidSemialgebraicMap f) : Finite (ConnectedComponents (paretoValues f)) :=
  hf.isEuclidSemialgebraic_paretoValues.finite_connectedComponents

theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_connectedComponentIn_paretoValues
    (hf : IsEuclidSemialgebraicMap f) (t : EuclideanSpace ℝ (Fin m)) :
    IsEuclidSemialgebraic (_root_.connectedComponentIn (paretoValues f) t) :=
  hf.isEuclidSemialgebraic_paretoValues.connectedComponentIn t

theorem IsEuclidSemialgebraicMap.finite_connectedComponents_weakParetoValues
    (hf : IsEuclidSemialgebraicMap f) : Finite (ConnectedComponents (weakParetoValues f)) :=
  hf.isEuclidSemialgebraic_weakParetoValues.finite_connectedComponents

theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_connectedComponentIn_weakParetoValues
    (hf : IsEuclidSemialgebraicMap f) (t : EuclideanSpace ℝ (Fin m)) :
    IsEuclidSemialgebraic (_root_.connectedComponentIn (weakParetoValues f) t) :=
  hf.isEuclidSemialgebraic_weakParetoValues.connectedComponentIn t

theorem IsEuclidSemialgebraicMap.finite_connectedComponents_paretoSolutions
    (hf : IsEuclidSemialgebraicMap f) : Finite (ConnectedComponents (paretoSolutions f)) :=
  hf.isEuclidSemialgebraic_paretoSolutions.finite_connectedComponents

theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_connectedComponentIn_paretoSolutions
    (hf : IsEuclidSemialgebraicMap f) (x : EuclideanSpace ℝ (Fin n)) :
    IsEuclidSemialgebraic (_root_.connectedComponentIn (paretoSolutions f) x) :=
  hf.isEuclidSemialgebraic_paretoSolutions.connectedComponentIn x

theorem IsEuclidSemialgebraicMap.finite_connectedComponents_weakParetoSolutions
    (hf : IsEuclidSemialgebraicMap f) : Finite (ConnectedComponents (weakParetoSolutions f)) :=
  hf.isEuclidSemialgebraic_weakParetoSolutions.finite_connectedComponents

theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_connectedComponentIn_weakParetoSolutions
    (hf : IsEuclidSemialgebraicMap f) (x : EuclideanSpace ℝ (Fin n)) :
    IsEuclidSemialgebraic (_root_.connectedComponentIn (weakParetoSolutions f) x) :=
  hf.isEuclidSemialgebraic_weakParetoSolutions.connectedComponentIn x

end ParetoValues

end Papers.arxiv_1611_07108
