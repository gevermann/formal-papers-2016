module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisi Jiang, Juling Zeng, "An Effective
   Limited Feedback Scheme for FD-MIMO Based on Noncoherent Detection and Kronecker Product
   Codebook", arXiv:1605.00724 (v1), https://arxiv.org/abs/1605.00724. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1605_00724.DualityAndDecomposition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fast Noncoherent PSK Sequence Detection and Linear-Complexity KPC Quantization

Formalizes Step 2 (Sweldens's $O(M\log M)$ noncoherent PSK sequence detection algorithm,
Algorithm 1) and Step 3 (final Kronecker beamforming vector assembly) of the limited-feedback
quantization scheme, proves exact prefix-sum evaluation and global optimality over the full
$N$-PSK codebook, and proves the $O(M_t)$ complexity bound when $M_{tH} \ge \log M_{tV}$ and
$M_{tV} \ge \log M_{tH}$.

## Main declarations

* `Papers.arxiv_1605_00724.psk_rotational_symmetry_reduce`: Reduction of the $N$-PSK GLRT
  phase search space from $[0, 2\pi)$ to $(-2\pi / N, 0]$ by rotational symmetry.
* `Papers.arxiv_1605_00724.quantizePSKFast`: Algorithm 1 fast noncoherent PSK sequence
  quantizer returning the phase-normalized codeword $\mathbf{w}^{opt}_X \in W_X$.
* `Papers.arxiv_1605_00724.prefixInnerProducts_eq_inner`: Exact identity equating the prefix
  sums of the recursion vector $v_X$ in Algorithm 1 with
  $\langle \hat{\mathbf{H}}_X, e_X^{g^{(b)}} \rangle$.
* `Papers.arxiv_1605_00724.quantizePSKFast_optimal`: Global optimality of Algorithm 1 over the
  entire $N^M$-element $N$-PSK codebook.
* `Papers.arxiv_1605_00724.quantizeKPC`, `Papers.arxiv_1605_00724.quantizeKPC_optimal_fullCorr`:
  Complete 3-step KPC quantizer
  $\mathbf{w}^{opt} = \mathrm{vec}(\mathbf{w}^{opt}_H(\mathbf{w}^{opt}_V)^T)$
  and its global optimality on fully correlated 3D channels.
* `Papers.arxiv_1605_00724.quantizeOps_le_linear`, `Papers.arxiv_1605_00724.quantizeOps_isBigO`:
  $O(M_{tH}\log M_{tH}) + O(M_{tV}\log M_{tV}) = O(M_t)$ complexity bounds.

## Source correspondence

* `globecom.tex` (`arXiv:1605.00724v1`): Section IV-B Step 2 & Step 3 (Algorithm 1, Eq. (14))
  and Section IV-C (Complexity).

## Formalization notes

* Following Section IV-A duality (`beamforming_duality_iff`), `quantizeKPC` passes the conjugated
  decomposed channels $\overline{\hat{\mathbf{H}}_V}, \overline{\hat{\mathbf{H}}_H}$ to Algorithm 1,
  makes Step 7's cumulative prefix sums explicit, and applies the $1/\sqrt{M}$ EGT normalization
  in Step 10; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00724

open Complex Real Asymptotics Filter

/-- Primitive $N$-th root of unity $e_X = \exp(2\pi j / N)$. -/
noncomputable def pskRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

lemma pskRoot_def (N : ℕ) :
    pskRoot N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) :=
  rfl

lemma pskRoot_ne_zero (N : ℕ) : pskRoot N ≠ 0 :=
  Complex.exp_ne_zero _

lemma pskRoot_zpow_eq_pskSymbol (N : ℕ) (k : ℤ) :
    pskRoot N ^ k = pskSymbol N k := by
  rw [pskRoot_def, pskSymbol_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Unnormalized $N$-PSK sequence $(e^{j 2\pi k_m / N})_{m < M}$ for integer phase vector `k`. -/
noncomputable def unnormPSK {M : ℕ} (N : ℕ) (k : Fin M → ℤ) : Fin M → ℂ :=
  fun m ↦ pskSymbol N (k m)

@[simp]
lemma unnormPSK_apply {M : ℕ} (N : ℕ) (k : Fin M → ℤ) (m : Fin M) :
    unnormPSK N k m = pskSymbol N (k m) :=
  rfl

lemma unnormPSK_ne_zero {M : ℕ} [NeZero M] (N : ℕ) (k : Fin M → ℤ) :
    unnormPSK N k ≠ 0 := by
  intro h0
  have h1 : ‖unnormPSK N k 0‖ = 0 := by
    rw [h0]
    simp
  simp at h1

lemma vecNormSq_unnormPSK {M : ℕ} (N : ℕ) (k : Fin M → ℤ) :
    vecNormSq (unnormPSK N k) = M := by
  rw [vecNormSq_def]
  simp

/-- Normalizing an integer phase vector `k : Fin M → ℤ` modulo `N` so its $0$-th entry is `0`
yields a valid index vector in `Fin M → Fin N` with `g 0 = 0`. -/
def normalizePhaseGrid {M N : ℕ} [NeZero M] [NeZero N] (k : Fin M → ℤ) : Fin M → Fin N :=
  fun m ↦ ⟨((k m - k 0) % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hnonneg : 0 ≤ (k m - k 0) % (N : ℤ) := Int.emod_nonneg _ hN.ne'
    have hlt : (k m - k 0) % (N : ℤ) < N := Int.emod_lt_of_pos _ hN
    omega⟩

@[simp]
lemma normalizePhaseGrid_zero {M N : ℕ} [NeZero M] [NeZero N] (k : Fin M → ℤ) :
    normalizePhaseGrid (N := N) k 0 = (0 : Fin N) := by
  ext
  simp [normalizePhaseGrid]

/-- Normalizing the initial phase to zero preserves the beamforming SNR gain. -/
theorem beamformingGain_normalizePhaseGrid_eq {M N : ℕ} [NeZero M] [NeZero N]
    (h : Fin M → ℂ) (k : Fin M → ℤ) :
    beamformingGain h (pskCodeword M N (normalizePhaseGrid (N := N) k)) =
      beamformingGain h (unnormPSK N k) := by
  have hM : (1 / Real.sqrt M : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  set c : ℂ := ((1 / Real.sqrt M : ℝ) : ℂ) * pskSymbol N (-k 0)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hM) ?_
    intro h0
    have := congr_arg norm h0
    simp at this
  have hvec : pskCodeword M N (normalizePhaseGrid (N := N) k) = c • unnormPSK N k := by
    ext m
    simp only [pskCodeword_apply, Pi.smul_apply, smul_eq_mul, unnormPSK_apply, c]
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hmod_nat : (((k m - k 0) % (N : ℤ)).toNat : ℤ) = (k m - k 0) % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
    have hsym_mod : pskSymbol N ((normalizePhaseGrid (N := N) k m : ℕ) : ℤ) =
        pskSymbol N (k m - k 0) := by
      have hcast : ((normalizePhaseGrid (N := N) k m : ℕ) : ℤ) = (k m - k 0) % (N : ℤ) := by
        simpa [normalizePhaseGrid] using hmod_nat
      rw [hcast, pskSymbol_def, pskSymbol_def]
      obtain ⟨q, hq⟩ : ∃ q : ℤ, k m - k 0 = (k m - k 0) % (N : ℤ) + (N : ℤ) * q :=
        ⟨(k m - k 0) / (N : ℤ), (Int.emod_add_mul_ediv _ _).symm⟩
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hsplit : (2 : ℂ) * Real.pi * Complex.I * ((k m - k 0 : ℤ) : ℂ) / (N : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * (((k m - k 0) % (N : ℤ) : ℤ) : ℂ) / (N : ℂ) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        conv_lhs => rw [hq]
        push_cast
        field_simp [hN_ne]
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsym_mod, sub_eq_add_neg, add_comm (k m) (-k 0), pskSymbol_add]
    ring
  rw [hvec, beamformingGain_smul h _ hc]

/-- Rotational symmetry reduction of the $N$-PSK phase search space from $[0, 2\pi)$ to
$(-2\pi / N, 0]$: shifting $\theta$ by a multiple of $2\pi / N$ permutes $N$-PSK sequences. -/
theorem psk_rotational_symmetry_reduce {M N : ℕ} [NeZero N] (k : Fin M → ℤ) (θ : ℝ) :
    ∃ (k' : Fin M → ℤ) (θ₀ : ℝ),
      θ₀ ∈ Set.Ioc (-(2 * Real.pi / (N : ℝ))) 0 ∧
      Complex.exp (Complex.I * (θ : ℂ)) • unnormPSK N k =
        Complex.exp (Complex.I * (θ₀ : ℂ)) • unnormPSK N k' := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set step : ℝ := 2 * Real.pi / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (mul_pos two_pos hpi_pos) hN_pos
  set q : ℤ := ⌈θ / step⌉
  refine ⟨fun m ↦ k m + q, θ - (q : ℝ) * step, ?_, ?_⟩
  · constructor
    · have hlt : (q : ℝ) < θ / step + 1 := Int.ceil_lt_add_one (θ / step)
      have := (lt_div_iff₀ hstep_pos).mp (by linarith : (q : ℝ) - 1 < θ / step)
      linarith
    · have hle : θ / step ≤ (q : ℝ) := Int.le_ceil (θ / step)
      have := (div_le_iff₀ hstep_pos).mp hle
      linarith
  · ext m
    simp only [Pi.smul_apply, smul_eq_mul, unnormPSK_apply, pskSymbol_add]
    have hphase : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ - (q : ℝ) * step : ℝ) : ℂ)) * pskSymbol N q := by
      rw [pskSymbol_def, ← Complex.exp_add]
      congr 1
      dsimp only [step]
      push_cast
      field_simp [hN_ne]
      ring
    rw [hphase]
    ring

/-- Step 2 of Algorithm 1: normalized phases
$\mathrm{arg}_X = \arg(\hat{\mathbf{H}}_X) \cdot N / (2\pi)$. -/
noncomputable def normPhase {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (m : Fin M) : ℝ :=
  (h m).arg * (N : ℝ) / (2 * Real.pi)

/-- Step 3 of Algorithm 1: initial rounded integer vector
$g_X = \mathrm{round}(\mathrm{arg}_X)$. -/
noncomputable def initGrid {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (m : Fin M) : ℤ :=
  round (normPhase N h m)

/-- Crossover angle residual $\delta_X(m) = g_X(m) - \mathrm{arg}_X(m) \in [-1/2, 1/2]$. -/
noncomputable def crossoverResidual {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (m : Fin M) : ℝ :=
  (initGrid N h m : ℝ) - normPhase N h m

lemma abs_crossoverResidual_le_half {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (m : Fin M) :
    |crossoverResidual N h m| ≤ 1 / 2 := by
  rw [crossoverResidual, abs_sub_comm]
  exact abs_sub_round (normPhase N h m)

/-- Step 4 of Algorithm 1: permutation $u_X : \mathrm{Fin}\,M \simeq \mathrm{Fin}\,M$ sorting
the crossover residuals $g_X - \mathrm{arg}_X$ in nondecreasing order. -/
noncomputable def sortCrossover {M : ℕ} (N : ℕ) (h : Fin M → ℂ) : Equiv.Perm (Fin M) :=
  Tuple.sort (crossoverResidual N h)

lemma monotone_crossoverResidual_sort {M : ℕ} (N : ℕ) (h : Fin M → ℂ) :
    Monotone (crossoverResidual N h ∘ sortCrossover N h) :=
  Tuple.monotone_sort (crossoverResidual N h)

/-- Step 5 of Algorithm 1: initial coordinate terms
$p_X(m) = \overline{\hat{H}_{X,m}} \cdot e_X^{g_X(m)}$. -/
noncomputable def initProdTerms {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (m : Fin M) : ℂ :=
  star (h m) * pskRoot N ^ initGrid N h m

/-- Candidate integer grid $g^{(b)}$ after flipping the first $b$ sorted coordinates
$u_X(0), \dots, u_X(b-1)$ by $+1$ (Step 8 of Algorithm 1). -/
noncomputable def candidateGrid {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (b : ℕ) (m : Fin M) : ℤ :=
  if ((sortCrossover N h).symm m : ℕ) < b then initGrid N h m + 1 else initGrid N h m

/-- Step 6 of Algorithm 1: recursion vector $v_X$ of length $M + 1$ whose $0$-th entry is
$\sum_{m} p_X(m)$ and whose $(r+1)$-st entry is $p_X(u_X(r)) \cdot (e_X - 1)$. -/
noncomputable def recursionVec {M : ℕ} (N : ℕ) (h : Fin M → ℂ) : Fin (M + 1) → ℂ :=
  Fin.cases (∑ m : Fin M, initProdTerms N h m)
    (fun r ↦ initProdTerms N h (sortCrossover N h r) * (pskRoot N - 1))

/-- Step 7 of Algorithm 1: prefix sums of the recursion vector $v_X$ up to step $b \le M$. -/
noncomputable def prefixInnerProducts {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (b : ℕ) : ℂ :=
  (∑ m : Fin M, initProdTerms N h m) +
    ∑ r ∈ Finset.filter (fun i : Fin M ↦ (i : ℕ) < b) Finset.univ,
      initProdTerms N h (sortCrossover N h r) * (pskRoot N - 1)

/-- `prefixInnerProducts N h b` equals the $b$-th prefix sum of `recursionVec N h`. -/
lemma prefixInnerProducts_eq_sum_recursionVec {M : ℕ} (N : ℕ) (h : Fin M → ℂ)
    (b : Fin (M + 1)) :
    prefixInnerProducts N h b =
      ∑ i ∈ Finset.filter (fun i : Fin (M + 1) ↦ (i : ℕ) ≤ (b : ℕ)) Finset.univ,
        recursionVec N h i := by
  have hfilter_eq :
      (Finset.filter (fun i : Fin (M + 1) ↦ (i : ℕ) ≤ (b : ℕ)) Finset.univ) =
        insert 0 ((Finset.filter (fun r : Fin M ↦ (r.succ : ℕ) ≤ (b : ℕ)) Finset.univ).map
          ⟨Fin.succ, Fin.succ_injective M⟩) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ r =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.succ_ne_zero, Finset.mem_map, Function.Embedding.coeFn_mk, false_or]
      exact ⟨fun h ↦ ⟨r, h, rfl⟩, fun ⟨r', hr', heq⟩ ↦ Fin.succ_injective M heq ▸ hr'⟩
  rw [hfilter_eq, Finset.sum_insert, Finset.sum_map, prefixInnerProducts]
  · simp only [recursionVec, Fin.cases_zero, Function.Embedding.coeFn_mk, Fin.cases_succ,
      Fin.val_succ, Nat.succ_le_iff]
  · simp

/-- Exact prefix-sum inner product theorem for Algorithm 1: for every step $b \le M$,
the $b$-th prefix sum of $v_X$ equals $\langle \hat{\mathbf{H}}_X, e_X^{g^{(b)}} \rangle$. -/
theorem prefixInnerProducts_eq_inner {M : ℕ} (N : ℕ) (h : Fin M → ℂ) (b : ℕ) :
    prefixInnerProducts N h b = hermInner h (unnormPSK N (candidateGrid N h b)) := by
  rw [prefixInnerProducts, hermInner_def]
  set u := sortCrossover N h
  have hreindex :
      (∑ r ∈ Finset.filter (fun i : Fin M ↦ (i : ℕ) < b) Finset.univ,
        initProdTerms N h (u r) * (pskRoot N - 1)) =
      ∑ m : Fin M, if ((u.symm m : ℕ) < b) then
        initProdTerms N h m * (pskRoot N - 1) else 0 := by
    calc
      (∑ r ∈ Finset.filter (fun i : Fin M ↦ (i : ℕ) < b) Finset.univ,
          initProdTerms N h (u r) * (pskRoot N - 1))
          = ∑ r : Fin M, if ((r : ℕ) < b) then
              initProdTerms N h (u r) * (pskRoot N - 1) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      _ = ∑ r : Fin M, if ((u.symm (u r) : ℕ) < b) then
            initProdTerms N h (u r) * (pskRoot N - 1) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp
      _ = ∑ m : Fin M, if ((u.symm m : ℕ) < b) then
            initProdTerms N h m * (pskRoot N - 1) else 0 :=
          Equiv.sum_comp u (fun m ↦ if ((u.symm m : ℕ) < b) then
            initProdTerms N h m * (pskRoot N - 1) else 0)
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [candidateGrid, unnormPSK_apply, initProdTerms]
  split_ifs with hm
  · rw [← pskRoot_zpow_eq_pskSymbol, zpow_add_one₀ (pskRoot_ne_zero N)]
    ring
  · rw [← pskRoot_zpow_eq_pskSymbol, add_zero]

/-- Step 7 of Algorithm 1: index $b^* \in \mathrm{Fin}\,M$ maximizing
$|\langle \hat{\mathbf{H}}_X, e_X^{g^{(b)}} \rangle|$. -/
noncomputable def bestCrossoverIdx (M : ℕ) [NeZero M] (N : ℕ) (h : Fin M → ℂ) : Fin M :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun b : Fin M ↦ ‖prefixInnerProducts N h b‖) Finset.univ_nonempty)

lemma norm_prefixInnerProducts_le_best (M : ℕ) [NeZero M] (N : ℕ) (h : Fin M → ℂ) (b : Fin M) :
    ‖prefixInnerProducts N h b‖ ≤ ‖prefixInnerProducts N h (bestCrossoverIdx M N h)‖ :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun b : Fin M ↦ ‖prefixInnerProducts N h b‖) Finset.univ_nonempty)).2 b (Finset.mem_univ b)

lemma norm_prefixInnerProducts_le_best_of_le (M : ℕ) [NeZero M] (N : ℕ) (h : Fin M → ℂ)
    {b : ℕ} (hb : b ≤ M) :
    ‖prefixInnerProducts N h b‖ ≤ ‖prefixInnerProducts N h (bestCrossoverIdx M N h)‖ := by
  rcases lt_or_eq_of_le hb with hlt | heq
  · exact norm_prefixInnerProducts_le_best M N h ⟨b, hlt⟩
  · subst b
    have hM_eq : unnormPSK N (candidateGrid (M := M) N h M) =
        pskRoot N • unnormPSK N (candidateGrid (M := M) N h 0) := by
      ext m
      have hm1 : ((sortCrossover N h).symm m : ℕ) < M := ((sortCrossover N h).symm m).2
      have hm0 : ¬ (((sortCrossover N h).symm m : ℕ) < 0) := Nat.not_lt_zero _
      simp only [unnormPSK_apply, candidateGrid, hm1, hm0, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, ← pskRoot_zpow_eq_pskSymbol, zpow_add_one₀ (pskRoot_ne_zero N)]
      ring
    have hinner_M : hermInner h (unnormPSK N (candidateGrid (M := M) N h M)) =
        pskRoot N * hermInner h (unnormPSK N (candidateGrid (M := M) N h 0)) := by
      simp only [hermInner_def, hM_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hnorm_root : ‖pskRoot N‖ = 1 := by
      rw [← zpow_one (pskRoot N), pskRoot_zpow_eq_pskSymbol]
      exact norm_pskSymbol N 1
    rw [prefixInnerProducts_eq_inner, hinner_M, norm_mul, hnorm_root, one_mul,
      ← prefixInnerProducts_eq_inner]
    have h0pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact norm_prefixInnerProducts_le_best M N h ⟨0, h0pos⟩

/-- Step 8–9 of Algorithm 1: optimal normalized phase grid $g^* \in (\mathrm{Fin}\,N)^M$
with $g^*(0) = 0$. -/
noncomputable def optimalGrid (M N : ℕ) [NeZero M] [NeZero N] (h : Fin M → ℂ) : Fin M → Fin N :=
  normalizePhaseGrid (N := N) (candidateGrid N h (bestCrossoverIdx M N h))

/-- Step 10 of Algorithm 1: fast noncoherent PSK sequence detection output
$\mathbf{w}^{opt}_X = \frac{1}{\sqrt{M}} e_X^{g^*}$. -/
noncomputable def quantizePSKFast (M N : ℕ) [NeZero M] [NeZero N] (h : Fin M → ℂ) : Fin M → ℂ :=
  pskCodeword M N (optimalGrid M N h)

/-- The output of Algorithm 1 belongs to the phase-normalized $N$-PSK codebook $W_X$. -/
theorem quantizePSKFast_mem_pskCodebook (M N : ℕ) [NeZero M] [NeZero N] (h : Fin M → ℂ) :
    quantizePSKFast M N h ∈ pskCodebook M N :=
  ⟨optimalGrid M N h, normalizePhaseGrid_zero _, rfl⟩

private lemma cos_two_pi_le_of_shifted_abs_le {x y y' : ℝ}
    (hy' : |y'| ≤ 1 / 2) (hxy' : |x| ≤ |y'|)
    (hshift : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * y')) :
    Real.cos (2 * Real.pi * y) ≤ Real.cos (2 * Real.pi * x) := by
  have hpi := Real.pi_pos
  rw [hshift, ← Real.cos_abs (2 * Real.pi * y'), ← Real.cos_abs (2 * Real.pi * x)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hpi]
    nlinarith
  · rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left hxy' (mul_pos (by positivity : (0 : ℝ) < 2) hpi).le

/-- Global NCSD optimality of Algorithm 1: for every received vector $\mathbf{y} \in \mathbb{C}^M$,
$\mathbf{w}^{opt}_X = \mathrm{quantizePSKFast}(\mathbf{y})$ minimizes the GLRT noncoherent
sequence detection distance over the entire $N^M$-element $N$-PSK codebook $W_X$. -/
theorem quantizePSKFast_glrt_optimal (M N : ℕ) [NeZero M] [NeZero N] (y : Fin M → ℂ)
    {v : Fin M → ℂ} (hv : v ∈ pskCodebook M N) :
    glrtMetric y (quantizePSKFast M N y) ≤ glrtMetric y v := by
  have hv_norm : vecNormSq v = 1 := by
    rcases hv with ⟨g, _, rfl⟩
    exact vecNormSq_pskCodeword g
  have hopt_norm : vecNormSq (quantizePSKFast M N y) = 1 :=
    vecNormSq_pskCodeword _
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, vecNormSq_def] at hv_norm
    simp at hv_norm
  have hopt_ne : quantizePSKFast M N y ≠ 0 := by
    intro h0
    rw [h0, vecNormSq_def] at hopt_norm
    simp at hopt_norm
  rw [glrtMetric_eq y (quantizePSKFast M N y) hopt_ne, glrtMetric_eq y v hv_ne,
    hv_norm, hopt_norm, div_one, div_one]
  refine sub_le_sub_left (sq_le_sq.mpr ?_) _
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  rcases hv with ⟨g, _, rfl⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hscale : ∀ (g : Fin M → Fin N),
      ‖hermInner y (pskCodeword M N g)‖ =
        (1 / Real.sqrt M) * ‖hermInner y (unnormPSK N fun m ↦ (g m : ℕ))‖ := by
    intro g
    have hsc : pskCodeword M N g =
        ((1 / Real.sqrt M : ℝ) : ℂ) • unnormPSK N (fun m ↦ (g m : ℕ)) := by
      ext m
      rfl
    have hinner_sc : hermInner y (pskCodeword M N g) =
        ((1 / Real.sqrt M : ℝ) : ℂ) * hermInner y (unnormPSK N fun m ↦ (g m : ℕ)) := by
      simp only [hermInner_def, hsc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hinner_sc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  have hnorm_grid : ∀ (z : Fin M → ℤ),
      ‖hermInner y (pskCodeword M N (normalizePhaseGrid (N := N) z))‖ =
        (1 / Real.sqrt M) * ‖hermInner y (unnormPSK N z)‖ := by
    intro z
    have hgain := beamformingGain_normalizePhaseGrid_eq (N := N) (fun m ↦ star (y m)) z
    rw [beamformingGain_def, beamformingGain_def, vecNormSq_pskCodeword,
      vecNormSq_unnormPSK, ← hermInner_star_eq_channelPair,
      ← hermInner_star_eq_channelPair, div_one] at hgain
    have hsq := congr_arg (fun t : ℝ ↦ t * (M : ℝ)) hgain
    simp only [star_star] at hsq
    rw [div_mul_cancel₀ _ hM_pos.ne'] at hsq
    have hnonneg1 : 0 ≤ ‖hermInner y (pskCodeword M N (normalizePhaseGrid (N := N) z))‖ :=
      norm_nonneg _
    have hnonneg2 : 0 ≤ (1 / Real.sqrt M) * ‖hermInner y (unnormPSK N z)‖ :=
      mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hsq2 : ‖hermInner y (pskCodeword M N (normalizePhaseGrid (N := N) z))‖ ^ 2 =
        ((1 / Real.sqrt M) * ‖hermInner y (unnormPSK N z)‖) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hM_pos.le]
      field_simp [hM_pos.ne']
      exact hsq
    nlinarith
  rw [quantizePSKFast, optimalGrid, hnorm_grid, hscale]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  set k : Fin M → ℤ := fun m ↦ (g m : ℕ)
  obtain ⟨θ, _, halign⟩ := exists_phase_align (hermInner y (unnormPSK N k))
  obtain ⟨k', θ₀, hθ₀, hrot⟩ := psk_rotational_symmetry_reduce (N := N) k θ
  have hnorm_eq : ‖hermInner y (unnormPSK N k)‖ =
      (Complex.exp (Complex.I * (θ₀ : ℂ)) * hermInner y (unnormPSK N k')).re := by
    rw [← halign]
    congr 1
    simp only [hermInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := congr_fun hrot m
    simp only [Pi.smul_apply, smul_eq_mul] at hm
    calc
      Complex.exp (Complex.I * (θ : ℂ)) * (star (y m) * unnormPSK N k m)
          = star (y m) * (Complex.exp (Complex.I * (θ : ℂ)) * unnormPSK N k m) := by ring
      _ = star (y m) * (Complex.exp (Complex.I * (θ₀ : ℂ)) * unnormPSK N k' m) := by rw [hm]
      _ = Complex.exp (Complex.I * (θ₀ : ℂ)) * (star (y m) * unnormPSK N k' m) := by ring
  set τ : ℝ := (-θ₀) * (N : ℝ) / (2 * Real.pi)
  have hτ_nonneg : 0 ≤ τ :=
    div_nonneg (mul_nonneg (neg_nonneg.mpr hθ₀.2) hN_pos.le) (mul_pos two_pos hpi_pos).le
  have hτ_lt_one : τ < 1 := by
    rw [div_lt_one (mul_pos two_pos hpi_pos)]
    have := (lt_div_iff₀ hN_pos).mp (by linarith [hθ₀.1] : -θ₀ < 2 * Real.pi / (N : ℝ))
    linarith
  set u := sortCrossover N y
  set S : Finset (Fin M) :=
    Finset.filter (fun r : Fin M ↦ crossoverResidual N y (u r) + 1 / 2 ≤ τ) Finset.univ
  set b : ℕ := S.card
  have hb_le : b ≤ M := by
    simpa [b] using Finset.card_le_univ S
  have hS_iff : ∀ r : Fin M, r ∈ S ↔ (r : ℕ) < b := by
    have hmono := monotone_crossoverResidual_sort N y
    have hdown : ∀ r₁ r₂ : Fin M, r₁ ≤ r₂ → r₂ ∈ S → r₁ ∈ S := by
      intro r₁ r₂ hr12 hr2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr2 ⊢
      have hle_cr : crossoverResidual N y (u r₁) ≤ crossoverResidual N y (u r₂) := hmono hr12
      linarith
    intro r
    constructor
    · intro hr
      have hsub : Finset.filter (fun i : Fin M ↦ i ≤ r) Finset.univ ⊆ S := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hdown i r hi hr
      have hcard_le := Finset.card_le_card hsub
      have hcard_Iic : (Finset.filter (fun i : Fin M ↦ i ≤ r) Finset.univ).card = r.1 + 1 := by
        have hset : Finset.filter (fun i : Fin M ↦ i ≤ r) Finset.univ = Finset.Iic r := by
          ext i; simp
        rw [hset, Fin.card_Iic]
      omega
    · intro hr_lt
      by_contra hr_not
      have hsub : S ⊆ Finset.filter (fun i : Fin M ↦ (i : ℕ) < (r : ℕ)) Finset.univ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        push Not at hge
        exact hr_not (hdown r i hge hi)
      have hcard_le := Finset.card_le_card hsub
      have hcard_Iio :
          (Finset.filter (fun i : Fin M ↦ (i : ℕ) < (r : ℕ)) Finset.univ).card = r.1 := by
        have hset :
            Finset.filter (fun i : Fin M ↦ (i : ℕ) < (r : ℕ)) Finset.univ = Finset.Iio r := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          rfl
        rw [hset, Fin.card_Iio]
      omega
  have hcand_eq_round : ∀ m : Fin M,
      candidateGrid N y b m = round (normPhase N y m + τ) := by
    intro m
    set r := u.symm m
    have hur : u r = m := u.apply_symm_apply m
    dsimp only [candidateGrid]
    split_ifs with hlt
    · have hrS : r ∈ S := (hS_iff r).mpr hlt
      dsimp only [S] at hrS
      rw [Finset.mem_filter] at hrS
      have hcr := hrS.2
      dsimp only [crossoverResidual, initGrid] at hcr
      rw [hur] at hcr
      have hres := abs_sub_round (normPhase N y m)
      rw [abs_sub_le_iff] at hres
      symm
      rw [round_eq_iff]
      dsimp only [initGrid]
      push_cast
      constructor <;> linarith
    · have hrS : r ∉ S := fun hmem ↦ hlt ((hS_iff r).mp hmem)
      dsimp only [S] at hrS
      rw [Finset.mem_filter, not_and_or, not_le] at hrS
      have hcr : τ < crossoverResidual N y (u r) + 1 / 2 :=
        hrS.resolve_left (not_not.mpr (Finset.mem_univ r))
      dsimp only [crossoverResidual, initGrid] at hcr
      rw [hur] at hcr
      have hres := abs_sub_round (normPhase N y m)
      rw [abs_sub_le_iff] at hres
      symm
      rw [round_eq_iff]
      dsimp only [initGrid]
      constructor <;> linarith
  have hterm_le : ∀ m : Fin M,
      (Complex.exp (Complex.I * (θ₀ : ℂ)) * (star (y m) * unnormPSK N k' m)).re ≤
        (Complex.exp (Complex.I * (θ₀ : ℂ)) *
          (star (y m) * unnormPSK N (candidateGrid N y b) m)).re := by
    intro m
    have hcos_form : ∀ z : ℤ,
        (Complex.exp (Complex.I * (θ₀ : ℂ)) * (star (y m) * pskSymbol N z)).re =
          ‖y m‖ * Real.cos (2 * Real.pi * (((z : ℝ) - (normPhase N y m + τ)) / (N : ℝ))) := by
      intro z
      have hdecomp := Complex.norm_mul_exp_arg_mul_I (y m)
      have hstar_m : star (y m) =
          ((‖y m‖ : ℝ) : ℂ) * Complex.exp (-((y m).arg : ℂ) * Complex.I) := by
        calc
          star (y m) = star (((‖y m‖ : ℝ) : ℂ) * Complex.exp (((y m).arg : ℂ) * Complex.I)) := by
                rw [hdecomp]
          _ = ((‖y m‖ : ℝ) : ℂ) * Complex.exp (-((y m).arg : ℂ) * Complex.I) := by
                rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
                  Complex.conj_ofReal, Complex.conj_I]
                ring
      rw [hstar_m, pskSymbol_def]
      have hexp_prod :
          Complex.exp (Complex.I * (θ₀ : ℂ)) *
            (((‖y m‖ : ℝ) : ℂ) * Complex.exp (-((y m).arg : ℂ) * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ))) =
          ((‖y m‖ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (((z : ℝ) - (normPhase N y m + τ)) / (N : ℝ)) : ℝ) : ℂ) *
              Complex.I) := by
        have harg_eq :
            Complex.I * (θ₀ : ℂ) + (-((y m).arg : ℂ) * Complex.I +
              2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)) =
            ((2 * Real.pi * (((z : ℝ) - (normPhase N y m + τ)) / (N : ℝ)) : ℝ) : ℂ) *
              Complex.I := by
          dsimp only [normPhase, τ]
          push_cast
          field_simp [hN_ne]
          ring
        calc
          Complex.exp (Complex.I * (θ₀ : ℂ)) *
              (((‖y m‖ : ℝ) : ℂ) * Complex.exp (-((y m).arg : ℂ) * Complex.I) *
                Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)))
              = ((‖y m‖ : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ₀ : ℂ)) *
                  (Complex.exp (-((y m).arg : ℂ) * Complex.I) *
                    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)))) := by ring
          _ = ((‖y m‖ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (θ₀ : ℂ) + (-((y m).arg : ℂ) * Complex.I +
                  2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ))) := by
                rw [← Complex.exp_add, ← Complex.exp_add]
          _ = ((‖y m‖ : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * (((z : ℝ) - (normPhase N y m + τ)) /
                  (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by rw [harg_eq]
      rw [hexp_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    simp only [unnormPSK_apply]
    rw [hcos_form (k' m), hcos_form (candidateGrid N y b m)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set wphase : ℝ := ((k' m : ℝ) - (normPhase N y m + τ)) / (N : ℝ)
    set q : ℤ := round wphase
    set wphase' : ℝ := wphase - (q : ℝ)
    have hcos_shift : Real.cos (2 * Real.pi * wphase) = Real.cos (2 * Real.pi * wphase') := by
      have hsplit : 2 * Real.pi * wphase = 2 * Real.pi * wphase' + (q : ℝ) * (2 * Real.pi) := by
        dsimp only [wphase']
        ring
      rw [hsplit, Real.cos_add_int_mul_two_pi]
    have hw'_eq : wphase' = (((k' m - (N : ℤ) * q : ℤ) : ℝ) - (normPhase N y m + τ)) / (N : ℝ) := by
      dsimp only [wphase', wphase]
      push_cast
      field_simp [hN_pos.ne']
      ring
    refine cos_two_pi_le_of_shifted_abs_le (abs_sub_round wphase) ?_ hcos_shift
    · change |(((candidateGrid N y b m : ℤ) : ℝ) - (normPhase N y m + τ)) / (N : ℝ)| ≤ |wphase'|
      rw [hcand_eq_round m, hw'_eq, abs_div, abs_div, abs_of_pos hN_pos, abs_sub_comm,
        abs_sub_comm ((k' m - (N : ℤ) * q : ℤ) : ℝ)]
      exact div_le_div_of_nonneg_right
        (round_le (normPhase N y m + τ) (k' m - (N : ℤ) * q)) hN_pos.le
  calc
    ‖hermInner y (unnormPSK N k)‖
        = (Complex.exp (Complex.I * (θ₀ : ℂ)) * hermInner y (unnormPSK N k')).re := hnorm_eq
    _ = ∑ m : Fin M,
          (Complex.exp (Complex.I * (θ₀ : ℂ)) * (star (y m) * unnormPSK N k' m)).re := by
          simp only [hermInner_def, Finset.mul_sum, Complex.re_sum]
    _ ≤ ∑ m : Fin M,
          (Complex.exp (Complex.I * (θ₀ : ℂ)) *
            (star (y m) * unnormPSK N (candidateGrid N y b) m)).re :=
          Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = (Complex.exp (Complex.I * (θ₀ : ℂ)) *
          hermInner y (unnormPSK N (candidateGrid N y b))).re := by
          simp only [hermInner_def, Finset.mul_sum, Complex.re_sum]
    _ ≤ ‖Complex.exp (Complex.I * (θ₀ : ℂ)) *
          hermInner y (unnormPSK N (candidateGrid N y b))‖ := Complex.re_le_norm _
    _ = ‖hermInner y (unnormPSK N (candidateGrid N y b))‖ := by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    _ = ‖prefixInnerProducts N y b‖ := by rw [prefixInnerProducts_eq_inner]
    _ ≤ ‖prefixInnerProducts N y (bestCrossoverIdx M N y)‖ :=
          norm_prefixInnerProducts_le_best_of_le M N y hb_le
    _ = ‖hermInner y (unnormPSK N (candidateGrid N y (bestCrossoverIdx M N y)))‖ := by
          rw [prefixInnerProducts_eq_inner]

/-- Global beamforming SNR gain optimality of Algorithm 1 applied to
$\mathbf{y} = \overline{\mathbf{H}}$ via Section IV-A duality (`beamforming_duality_iff`). -/
theorem quantizePSKFast_optimal (M N : ℕ) [NeZero M] [NeZero N] (H : Fin M → ℂ)
    {v : Fin M → ℂ} (hv : v ∈ pskCodebook M N) :
    beamformingGain H v ≤ beamformingGain H (quantizePSKFast M N (fun m ↦ star (H m))) := by
  have hv_ne : v ≠ 0 := by
    rcases hv with ⟨g, _, rfl⟩
    intro h0
    have hnorm := vecNormSq_pskCodeword (M := M) (N := N) g
    rw [h0, vecNormSq_def] at hnorm
    simp at hnorm
  have hopt_ne : quantizePSKFast M N (fun m ↦ star (H m)) ≠ 0 := by
    have hnorm : vecNormSq (quantizePSKFast M N (fun m ↦ star (H m))) = 1 :=
      vecNormSq_pskCodeword _
    intro h0
    rw [h0, vecNormSq_def] at hnorm
    simp at hnorm
  exact (beamforming_duality_iff H (quantizePSKFast M N (fun m ↦ star (H m))) v hopt_ne hv_ne).mpr
    (quantizePSKFast_glrt_optimal M N (fun m ↦ star (H m)) hv)

/-- Step 3 of the KPC quantization scheme: given vertical and horizontal constellation sizes
$N_V, N_H \ge 1$ and 3D channel vector
$\mathbf{H} : \mathrm{Fin}\,M_{tV} \times \mathrm{Fin}\,M_{tH} \to \mathbb{C}$,
decompose $\mathbf{H}$ into $(\hat{\mathbf{H}}_V, \hat{\mathbf{H}}_H)$, run Algorithm 1
in parallel on the dual NCSD inputs $(\overline{\hat{\mathbf{H}}_V}, \overline{\hat{\mathbf{H}}_H})$
to obtain $\mathbf{w}^{opt}_V, \mathbf{w}^{opt}_H$, and form
$\mathbf{w}^{opt} = \mathrm{vec}(\mathbf{w}^{opt}_H (\mathbf{w}^{opt}_V)^T)
= \mathbf{w}^{opt}_V \otimes \mathbf{w}^{opt}_H$. -/
noncomputable def quantizeKPC {M_tV M_tH : ℕ} [NeZero M_tV] [NeZero M_tH]
    (N_V N_H : ℕ) [NeZero N_V] [NeZero N_H]
    (H : Fin M_tV × Fin M_tH → ℂ) : Fin M_tV × Fin M_tH → ℂ :=
  vecKron (quantizePSKFast M_tV N_V (fun n ↦ star (decompV H n)))
    (quantizePSKFast M_tH N_H (fun m ↦ star (decompH H m)))

/-- The quantized beamforming vector $\mathbf{w}^{opt}$ belongs to the Kronecker Product
Codebook $W_K = W_V \otimes W_H$. -/
theorem quantizeKPC_mem_kpcCodebook {M_tV M_tH : ℕ} [NeZero M_tV] [NeZero M_tH]
    (N_V N_H : ℕ) [NeZero N_V] [NeZero N_H]
    (H : Fin M_tV × Fin M_tH → ℂ) :
    quantizeKPC N_V N_H H ∈ kpcCodebook M_tV M_tH N_V N_H :=
  ⟨_, quantizePSKFast_mem_pskCodebook M_tV N_V _, _,
    quantizePSKFast_mem_pskCodebook M_tH N_H _, rfl⟩

/-- End-to-end global optimality on fully spatially correlated 3D channels: for any
$\alpha \ne 0$ and AoD $(\theta, \varphi)$, the low-complexity 3-step KPC quantizer attains
the exact global maximum of beamforming SNR gain over the entire KPC $W_K$. -/
theorem quantizeKPC_optimal_fullCorr (P : UPAParams) {α : ℂ} (hα : α ≠ 0) (θ φ : ℝ)
    (N_V N_H : ℕ) [NeZero N_V] [NeZero N_H]
    {v : Fin P.M_tV × Fin P.M_tH → ℂ}
    (hv :
      have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
      have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
      v ∈ kpcCodebook P.M_tV P.M_tH N_V N_H) :
    have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
    have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
    beamformingGain (fullCorrChannel P α θ φ) v ≤
      beamformingGain (fullCorrChannel P α θ φ)
        (quantizeKPC N_V N_H (fullCorrChannel P α θ φ)) := by
  have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
  have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
  rw [mem_kpcCodebook_iff] at hv
  rcases hv with ⟨v_V, hv_V, v_H, hv_H, rfl⟩
  exact fullCorr_joint_optimality_of_subproblems P hα θ φ
    (pskCodebook P.M_tV N_V) (pskCodebook P.M_tH N_H)
    (fun u_V hu_V ↦ quantizePSKFast_optimal P.M_tV N_V _ hu_V)
    (fun u_H hu_H ↦ quantizePSKFast_optimal P.M_tH N_H _ hu_H)
    v_V hv_V v_H hv_H

/-- Dominant arithmetic/comparison operation count of the 3-step KPC quantization scheme:
$O(M_{tH} \log M_{tH}) + O(M_{tV} \log M_{tV}) + O(M_t)$ modeled as
$M_{tH} \log M_{tH} + M_{tV} \log M_{tV} + M_{tH} M_{tV}$. -/
noncomputable def quantizeOps (M_tH M_tV : ℕ) : ℝ :=
  (M_tH : ℝ) * Real.log M_tH + (M_tV : ℝ) * Real.log M_tV + (M_tH : ℝ) * (M_tV : ℝ)

lemma quantizeOps_def (M_tH M_tV : ℕ) :
    quantizeOps M_tH M_tV =
      (M_tH : ℝ) * Real.log M_tH + (M_tV : ℝ) * Real.log M_tV + (M_tH : ℝ) * (M_tV : ℝ) :=
  rfl

/-- Linear complexity bound (Section IV-C): whenever $M_{tH} \ge \log M_{tV}$ and
$M_{tV} \ge \log M_{tH}$, the total quantization complexity is bounded by $3 M_t = O(M_t)$. -/
theorem quantizeOps_le_linear {M_tH M_tV : ℕ}
    (h1 : Real.log M_tV ≤ (M_tH : ℝ)) (h2 : Real.log M_tH ≤ (M_tV : ℝ)) :
    quantizeOps M_tH M_tV ≤ 3 * ((M_tH * M_tV : ℕ) : ℝ) := by
  rw [quantizeOps_def, Nat.cast_mul]
  have hH_nonneg : (0 : ℝ) ≤ M_tH := Nat.cast_nonneg _
  have hV_nonneg : (0 : ℝ) ≤ M_tV := Nat.cast_nonneg _
  have hterm1 : (M_tH : ℝ) * Real.log M_tH ≤ (M_tH : ℝ) * (M_tV : ℝ) :=
    mul_le_mul_of_nonneg_left h2 hH_nonneg
  have hterm2 : (M_tV : ℝ) * Real.log M_tV ≤ (M_tV : ℝ) * (M_tH : ℝ) :=
    mul_le_mul_of_nonneg_left h1 hV_nonneg
  linarith

/-- Asymptotic $O(M_t)$ complexity along any UPA family satisfying $M_{tH} \ge \log M_{tV}$
and $M_{tV} \ge \log M_{tH}$. -/
theorem quantizeOps_isBigO {ι : Type*} {l : Filter ι} (M_tH M_tV : ι → ℕ)
    (h1 : ∀ i, Real.log (M_tV i) ≤ (M_tH i : ℝ))
    (h2 : ∀ i, Real.log (M_tH i) ≤ (M_tV i : ℝ)) :
    (fun i ↦ quantizeOps (M_tH i) (M_tV i)) =O[l]
      (fun i ↦ ((M_tH i * M_tV i : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 3 (Eventually.of_forall fun i ↦ ?_)
  have hnonneg : 0 ≤ quantizeOps (M_tH i) (M_tV i) := by
    rw [quantizeOps_def]
    have hlogH : 0 ≤ Real.log (M_tH i) := Real.log_natCast_nonneg _
    have hlogV : 0 ≤ Real.log (M_tV i) := Real.log_natCast_nonneg _
    positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact quantizeOps_le_linear (h1 i) (h2 i)

end Papers.arxiv_1605_00724
