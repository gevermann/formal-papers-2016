module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_1605_08290.BregmanFrame
public import Papers.arxiv_1605_08290.PreliminaryTools

/-!
# Multi-Block Bregman Alternating Minimization Frame (Section 4)

Formalizes the multi-block model and Gauss–Seidel Bregman frame from Section 4 of
`arXiv:1605.08290v1` (Eqs. (32)–(33)): the $n$-block composite objective `multiBlockCompositeObj` on
`PiLp 2 E`, its properness/finiteness/lower-semicontinuity API, the Gauss–Seidel intermediate sweep
constructor `afterBlock`, the `n = 2` reduction via `twoBlockPair`, the algorithm predicate
`IsMultiBlockBregmanAMSeq`, monotone and sufficient decrease (`multiBlock_monotone_descent`,
`multiBlock_sufficient_decrease`), and exact product limiting subdifferential calculus
(`mem_limitingSubdiff_sum_pi_iff`, `mem_limitingSubdiff_multiBlock_iff`,
`zero_mem_limitingSubdiff_multiBlock_iff`).

## Main declarations

- `Papers.arxiv_1605_08290.multiBlockCompositeObj`,
  `Papers.arxiv_1605_08290.multiBlockCompositeObj_ne_bot`,
  `Papers.arxiv_1605_08290.multiBlockCompositeObj_ne_top_iff`,
  `Papers.arxiv_1605_08290.multiBlockCompositeObj_toReal`,
  `Papers.arxiv_1605_08290.lowerSemicontinuous_multiBlockCompositeObj`.
- `Papers.arxiv_1605_08290.afterBlock`,
  `Papers.arxiv_1605_08290.twoBlockPair`,
  `Papers.arxiv_1605_08290.multiBlockCompositeObj_fin2`.
- `Papers.arxiv_1605_08290.IsMultiBlockBregmanAMSeq`,
  `Papers.arxiv_1605_08290.isBregmanAMSeq_iff_isMultiBlockBregmanAMSeq_fin2`,
  `Papers.arxiv_1605_08290.multiBlock_monotone_descent`,
  `Papers.arxiv_1605_08290.multiBlock_sufficient_decrease`,
  `Papers.arxiv_1605_08290.multiBlock_step_ne_top`,
  `Papers.arxiv_1605_08290.multiBlock_sufficient_decrease_toReal`.
- `Papers.arxiv_1605_08290.mem_limitingSubdiff_sum_pi_iff`,
  `Papers.arxiv_1605_08290.mem_limitingSubdiff_multiBlock_iff`,
  `Papers.arxiv_1605_08290.zero_mem_limitingSubdiff_multiBlock_iff`.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Section 4):
  - Eq. (32) (lines 329–331): `multiBlockCompositeObj`.
  - Eq. (33) (lines 333–335): `afterBlock`, `IsMultiBlockBregmanAMSeq`,
    `isBregmanAMSeq_iff_isMultiBlockBregmanAMSeq_fin2`.
  - Monotone/sufficient decrease and critical-point calculus (line 336):
    `multiBlock_monotone_descent`, `multiBlock_sufficient_decrease`,
    `multiBlock_sufficient_decrease_toReal`, `zero_mem_limitingSubdiff_multiBlock_iff`.

## Formalization notes

Eq. (33) (line 334) contains a minor typographical misprint $B_{\phi_i^k}(y, y^k)$ for
$B_{\phi_i^k}(x, x_i^k)$; the formalization implements the intended block argument
$B_{\phi_i^k}(u, x_i^k)$. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Optimization Set
open scoped InnerProductSpace Topology

/-! ### Multi-Block Composite Model and Gauss–Seidel Scheme (Section 4) -/

section MultiBlockModel

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, EReal.coe_add, ih, Finset.sum_insert hi]

private lemma sum_ereal_ne_bot {n : ℕ} {a : Fin n → EReal} (h : ∀ i, a i ≠ ⊥) :
    ∑ i : Fin n, a i ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
    EReal.zero_ne_bot fun i _ ↦ h i

private lemma sum_ereal_ne_top_iff {n : ℕ} {a : Fin n → EReal} (h : ∀ i, a i ≠ ⊥) :
    (∑ i : Fin n, a i) ≠ ⊤ ↔ ∀ i, a i ≠ ⊤ := by
  constructor
  · intro hsum i htop
    have hsplit : ∑ j : Fin n, a j = a i + ∑ j ∈ Finset.univ.erase i, a j :=
      (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i, a j ≠ ⊥ :=
      Finset.sum_induction a (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
        EReal.zero_ne_bot fun j _ ↦ h j
    rw [hsplit, htop, EReal.top_add_of_ne_bot hrest] at hsum
    exact hsum rfl
  · intro htop
    exact Finset.sum_induction a (· ≠ ⊤) (fun _ _ ha hb ↦ EReal.add_ne_top ha hb)
      EReal.zero_ne_top fun i _ ↦ htop i

private lemma sum_ereal_toReal {n : ℕ} {a : Fin n → EReal}
    (hb : ∀ i, a i ≠ ⊥) (ht : ∀ i, a i ≠ ⊤) :
    (∑ i : Fin n, a i).toReal = ∑ i : Fin n, (a i).toReal := by
  have heq : ∑ i : Fin n, a i = ((∑ i : Fin n, (a i).toReal : ℝ) : EReal) := by
    rw [coe_finset_sum_ereal]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (ht i) (hb i)).symm
  rw [heq, EReal.toReal_coe]

private lemma sum_ereal_update {n : ℕ} {E : Fin n → Type*} (f : ∀ i, E i → EReal)
    (v : ∀ i, E i) (i : Fin n) (u : E i) :
    (∑ j : Fin n, f j (Function.update v i u j)) =
      f i u + ∑ j ∈ Finset.univ.erase i, f j (v j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f j (Function.update v i u j))
    (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma sum_ereal_erase {n : ℕ} {E : Fin n → Type*} (f : ∀ i, E i → EReal)
    (v : ∀ i, E i) (i : Fin n) :
    (∑ j : Fin n, f j (v j)) = f i (v i) + ∑ j ∈ Finset.univ.erase i, f j (v j) :=
  (Finset.add_sum_erase Finset.univ (fun j ↦ f j (v j)) (Finset.mem_univ i)).symm

variable {n : ℕ} {E : Fin n → Type*}

/-- Multi-block composite objective
$\Phi(x_1, \dots, x_n) = H(x_1, \dots, x_n) + \sum_{i=1}^n f_i(x_i)$ on `PiLp 2 E`. -/
noncomputable def multiBlockCompositeObj (f : ∀ i, E i → EReal) (H : (∀ i, E i) → ℝ)
    (x : PiLp 2 E) : EReal :=
  (H x.ofLp : EReal) + ∑ i : Fin n, f i (x i)

/-- Definitional unfolding of `multiBlockCompositeObj`. -/
theorem multiBlockCompositeObj_def (f : ∀ i, E i → EReal) (H : (∀ i, E i) → ℝ)
    (x : PiLp 2 E) :
    multiBlockCompositeObj f H x = (H x.ofLp : EReal) + ∑ i : Fin n, f i (x i) := rfl

/-- Evaluation formula for `multiBlockCompositeObj` on `WithLp.toLp 2 v`. -/
@[simp, grind =]
theorem multiBlockCompositeObj_apply (f : ∀ i, E i → EReal) (H : (∀ i, E i) → ℝ)
    (v : ∀ i, E i) :
    multiBlockCompositeObj f H (WithLp.toLp 2 v) = (H v : EReal) + ∑ i : Fin n, f i (v i) := rfl

/-- If each block functional `f i` never takes `⊥`, then `multiBlockCompositeObj f H` never
takes `⊥`. -/
theorem multiBlockCompositeObj_ne_bot {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ}
    (hf : ∀ i u, f i u ≠ ⊥) (x : PiLp 2 E) :
    multiBlockCompositeObj f H x ≠ ⊥ := by
  rw [multiBlockCompositeObj_def]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, sum_ereal_ne_bot fun i ↦ hf i (x i)⟩

/-- Finiteness characterization for `multiBlockCompositeObj` when each `f i` never takes `⊥`. -/
theorem multiBlockCompositeObj_ne_top_iff {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ}
    (hf : ∀ i u, f i u ≠ ⊥) (x : PiLp 2 E) :
    multiBlockCompositeObj f H x ≠ ⊤ ↔ ∀ i : Fin n, f i (x i) ≠ ⊤ := by
  rw [multiBlockCompositeObj_def]
  constructor
  · intro htop
    rw [← sum_ereal_ne_top_iff (fun i ↦ hf i (x i))]
    intro hsum
    exact htop (by rw [hsum, EReal.coe_add_top])
  · intro htop
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      ((sum_ereal_ne_top_iff (fun i ↦ hf i (x i))).2 htop)

/-- Real-valued decomposition of `multiBlockCompositeObj f H` at a point where every block
functional is finite. -/
theorem multiBlockCompositeObj_toReal {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ}
    (hf_bot : ∀ i u, f i u ≠ ⊥) {x : PiLp 2 E} (hx : ∀ i, f i (x i) ≠ ⊤) :
    (multiBlockCompositeObj f H x).toReal = H x.ofLp + ∑ i : Fin n, (f i (x i)).toReal := by
  have hsum_top : (∑ i : Fin n, f i (x i)) ≠ ⊤ :=
    (sum_ereal_ne_top_iff (fun i ↦ hf_bot i _)).2 hx
  have hsum_bot : (∑ i : Fin n, f i (x i)) ≠ ⊥ := sum_ereal_ne_bot fun i ↦ hf_bot i _
  have hsr := sum_ereal_toReal (fun i ↦ hf_bot i _) hx
  rw [multiBlockCompositeObj_def, ← EReal.coe_toReal hsum_top hsum_bot, hsr,
    ← EReal.coe_add, EReal.toReal_coe]

/-- Lower semicontinuity of `multiBlockCompositeObj f H` when each block functional `f i` is
proper (never `⊥`) and lower semicontinuous and `H` is continuous. -/
theorem lowerSemicontinuous_multiBlockCompositeObj [∀ i, TopologicalSpace (E i)]
    {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ} (hf_bot : ∀ i a, f i a ≠ ⊥)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i)) (hH_cont : Continuous H) :
    LowerSemicontinuous (multiBlockCompositeObj f H) := by
  have hH_lsc : LowerSemicontinuous (fun x : PiLp 2 E ↦ (H x.ofLp : EReal)) :=
    (continuous_coe_real_ereal.comp (hH_cont.comp (PiLp.continuous_ofLp 2 E))).lowerSemicontinuous
  have hsum_aux : ∀ s : Finset (Fin n),
      LowerSemicontinuous (fun x : PiLp 2 E ↦ ∑ i ∈ s, f i (x i)) ∧
        ∀ x : PiLp 2 E, (∑ i ∈ s, f i (x i)) ≠ ⊥ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa using continuous_const.lowerSemicontinuous, fun _ ↦ by simp⟩
    | insert a s ha ih =>
      have ha_lsc : LowerSemicontinuous (fun x : PiLp 2 E ↦ f a (x a)) :=
        (hf_lsc a).comp ((continuous_apply a).comp (PiLp.continuous_ofLp 2 E))
      refine ⟨?_, fun x ↦ ?_⟩
      · have heq : (fun x : PiLp 2 E ↦ ∑ i ∈ insert a s, f i (x i)) =
            fun x : PiLp 2 E ↦ f a (x a) + ∑ i ∈ s, f i (x i) := by
          ext x; exact Finset.sum_insert ha
        rw [heq]
        exact ha_lsc.add' ih.1 fun x ↦
          EReal.continuousAt_add (.inr (ih.2 x)) (.inl (hf_bot a (x a)))
      · rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.2 ⟨hf_bot a (x a), ih.2 x⟩
  have hsum := hsum_aux Finset.univ
  have heq : multiBlockCompositeObj f H =
      fun x : PiLp 2 E ↦ (H x.ofLp : EReal) + ∑ i : Fin n, f i (x i) :=
    funext (multiBlockCompositeObj_def f H)
  rw [heq]
  exact hH_lsc.add' hsum.1 fun x ↦
    EReal.continuousAt_add (.inr (hsum.2 x)) (.inl (EReal.coe_ne_bot _))

/-- Gauss–Seidel intermediate sweep vector after updating blocks `0, ..., m - 1` from `x_cur` to
`x_next`. -/
def afterBlock (x_next x_cur : ∀ i, E i) (m : ℕ) (j : Fin n) : E j :=
  if (j : ℕ) < m then x_next j else x_cur j

/-- Definitional unfolding of `afterBlock`. -/
theorem afterBlock_def (x_next x_cur : ∀ i, E i) (m : ℕ) (j : Fin n) :
    afterBlock x_next x_cur m j = if (j : ℕ) < m then x_next j else x_cur j := rfl

@[simp, grind =]
theorem afterBlock_apply_lt (x_next x_cur : ∀ i, E i) {m : ℕ} {j : Fin n} (hj : (j : ℕ) < m) :
    afterBlock x_next x_cur m j = x_next j := by
  simp [afterBlock, hj]

@[simp, grind =]
theorem afterBlock_apply_ge (x_next x_cur : ∀ i, E i) {m : ℕ} {j : Fin n} (hj : m ≤ (j : ℕ)) :
    afterBlock x_next x_cur m j = x_cur j := by
  simp [afterBlock, not_lt.2 hj]

@[simp, grind =]
theorem afterBlock_zero (x_next x_cur : ∀ i, E i) :
    afterBlock x_next x_cur 0 = x_cur := by
  funext j; simp [afterBlock]

@[simp, grind =]
theorem afterBlock_self (x_next x_cur : ∀ i, E i) :
    afterBlock x_next x_cur n = x_next := by
  funext j; simp [afterBlock, j.isLt]

/-- Updating block `i` of `afterBlock x_next x_cur i.val` to `x_cur i` leaves the vector
unchanged. -/
theorem afterBlock_update_cur (x_next x_cur : ∀ i, E i) (i : Fin n) :
    Function.update (afterBlock x_next x_cur i.val) i (x_cur i) =
      afterBlock x_next x_cur i.val := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Updating block `i` of `afterBlock x_next x_cur i.val` to `x_next i` yields
`afterBlock x_next x_cur (i.val + 1)`. -/
theorem afterBlock_update_next (x_next x_cur : ∀ i, E i) (i : Fin n) :
    Function.update (afterBlock x_next x_cur i.val) i (x_next i) =
      afterBlock x_next x_cur (i.val + 1) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [afterBlock]
  · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
    by_cases hlt : (j : ℕ) < (i : ℕ)
    · have hlt' : (j : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [Function.update_of_ne hj, afterBlock, hlt, hlt']
    · have hge : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      simp [Function.update_of_ne hj, afterBlock, hlt, not_lt.2 hge]

/-- Pairing constructor identifying `(E 0) × (E 1)` with `∀ i : Fin 2, E i`. -/
def twoBlockPair {E : Fin 2 → Type*} (u : E 0) (v : E 1) : ∀ i : Fin 2, E i
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v

@[simp, grind =]
theorem twoBlockPair_zero {E : Fin 2 → Type*} (u : E 0) (v : E 1) :
    twoBlockPair u v 0 = u := rfl

@[simp, grind =]
theorem twoBlockPair_one {E : Fin 2 → Type*} (u : E 0) (v : E 1) :
    twoBlockPair u v 1 = v := rfl

@[simp]
theorem twoBlockPair_eta {E : Fin 2 → Type*} (v : ∀ i : Fin 2, E i) :
    twoBlockPair (v 0) (v 1) = v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Identification of `multiBlockCompositeObj` for `n = 2` with `twoBlockCompositeObj`. -/
theorem multiBlockCompositeObj_fin2 {E : Fin 2 → Type*} (f : ∀ i, E i → EReal)
    (H : (∀ i, E i) → ℝ) (y : E 0) (z : E 1) :
    multiBlockCompositeObj f H (WithLp.toLp 2 (twoBlockPair y z)) =
      twoBlockCompositeObj (f 0) (fun p ↦ H (twoBlockPair p.1 p.2)) (f 1)
        (WithLp.toLp 2 (y, z)) := by
  simp only [multiBlockCompositeObj_apply, twoBlockCompositeObj_apply, Fin.sum_univ_two,
    twoBlockPair_zero, twoBlockPair_one]
  ac_rfl

end MultiBlockModel

section MultiBlockScheme

variable {n : ℕ} {E : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Multi-block Gauss–Seidel Bregman alternating minimization sequence: each block `i : Fin n`
is updated by minimizing
$H(x_1^{k+1}, \dots, x_{i-1}^{k+1}, u, x_{i+1}^k, \dots, x_n^k) + f_i(u) + B_{\phi_i^k}(u, x_i^k)$.
-/
def IsMultiBlockBregmanAMSeq (H : (∀ i, E i) → ℝ) (f : ∀ i, E i → EReal)
    (φ : ∀ i, ℕ → E i → ℝ) (x : ℕ → ∀ i, E i) : Prop :=
  ∀ (k : ℕ) (i : Fin n),
    IsMinOn
      (fun u : E i ↦
        (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i u) : EReal) + f i u +
          (bregmanDivergence (φ i k) u (x k i) : EReal))
      Set.univ (x (k + 1) i)

/-- Definitional unfolding of `IsMultiBlockBregmanAMSeq`. -/
theorem isMultiBlockBregmanAMSeq_def (H : (∀ i, E i) → ℝ) (f : ∀ i, E i → EReal)
    (φ : ∀ i, ℕ → E i → ℝ) (x : ℕ → ∀ i, E i) :
    IsMultiBlockBregmanAMSeq H f φ x =
      ∀ (k : ℕ) (i : Fin n),
        IsMinOn
          (fun u : E i ↦
            (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i u) : EReal) + f i u +
              (bregmanDivergence (φ i k) u (x k i) : EReal))
          Set.univ (x (k + 1) i) := rfl

/-- Simplification equivalence for `IsMultiBlockBregmanAMSeq`. -/
@[simp, grind =]
theorem isMultiBlockBregmanAMSeq_iff {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i} :
    IsMultiBlockBregmanAMSeq H f φ x ↔
      ∀ (k : ℕ) (i : Fin n),
        IsMinOn
          (fun u : E i ↦
            (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i u) : EReal) + f i u +
              (bregmanDivergence (φ i k) u (x k i) : EReal))
          Set.univ (x (k + 1) i) := Iff.rfl

/-- Exact reduction of `IsMultiBlockBregmanAMSeq` at `n = 2` to the two-block scheme
`IsBregmanAMSeq`. -/
theorem isBregmanAMSeq_iff_isMultiBlockBregmanAMSeq_fin2 {E : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (H : (∀ i : Fin 2, E i) → ℝ) (f : ∀ i : Fin 2, E i → EReal)
    (φ : ∀ i : Fin 2, ℕ → E i → ℝ) (x : ℕ → ∀ i : Fin 2, E i) :
    IsBregmanAMSeq (fun p : E 0 × E 1 ↦ H (twoBlockPair p.1 p.2))
        (f 0) (f 1) (φ 0) (φ 1) (fun k ↦ x k 0) (fun k ↦ x k 1) ↔
      IsMultiBlockBregmanAMSeq H f φ x := by
  simp only [isBregmanAMSeq_iff, isMultiBlockBregmanAMSeq_iff, Fin.forall_fin_two]
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · have hupd : ∀ u : E 0,
        Function.update (afterBlock (x (k + 1)) (x k) (0 : Fin 2).val) 0 u =
          twoBlockPair u (x k 1) := fun u ↦ by
      funext j; fin_cases j <;> simp
    simp only [hupd]
  · have hupd : ∀ v : E 1,
        Function.update (afterBlock (x (k + 1)) (x k) (1 : Fin 2).val) 1 v =
          twoBlockPair (x (k + 1) 0) v := fun v ↦ by
      funext j; fin_cases j <;> simp
    simp only [hupd]

private lemma multiBlock_step_decrease {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    {k : ℕ} {i : Fin n} {ν : ℝ}
    (hφ_sc : StrongConvexOn Set.univ ν (φ i k))
    (hφ_diff : DifferentiableAt ℝ (φ i k) (x k i)) :
    multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) (i.val + 1))) +
        ((ν / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal) ≤
      multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) i.val)) := by
  have hmin := (hseq k i) (Set.mem_univ (x k i))
  change (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i (x (k + 1) i)) : EReal) +
      f i (x (k + 1) i) + (bregmanDivergence (φ i k) (x (k + 1) i) (x k i) : EReal) ≤
      (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i (x k i)) : EReal) +
      f i (x k i) + (bregmanDivergence (φ i k) (x k i) (x k i) : EReal) at hmin
  rw [afterBlock_update_next, afterBlock_update_cur, bregmanDivergence_self, EReal.coe_zero,
    add_zero] at hmin
  have hB := bregmanDivergence_ge_half_mul_norm_sq hφ_sc (Set.mem_univ (x (k + 1) i))
    (Set.mem_univ (x k i)) hφ_diff
  have hstep : (H (afterBlock (x (k + 1)) (x k) (i.val + 1)) : EReal) + f i (x (k + 1) i) +
      ((ν / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal) ≤
      (H (afterBlock (x (k + 1)) (x k) i.val) : EReal) + f i (x k i) :=
    (add_le_add (le_refl _) (EReal.coe_le_coe_iff.2 hB)).trans hmin
  let rest : EReal := ∑ j ∈ Finset.univ.erase i, f j (afterBlock (x (k + 1)) (x k) i.val j)
  have hsum_lhs : (∑ j : Fin n, f j (afterBlock (x (k + 1)) (x k) (i.val + 1) j)) =
      f i (x (k + 1) i) + rest := by
    rw [← afterBlock_update_next, sum_ereal_update]
  have hsum_rhs : (∑ j : Fin n, f j (afterBlock (x (k + 1)) (x k) i.val j)) =
      f i (x k i) + rest := by
    rw [sum_ereal_erase, afterBlock_apply_ge _ _ (le_refl i.val)]
  simp only [multiBlockCompositeObj_apply, hsum_lhs, hsum_rhs]
  have hadd := add_le_add hstep (le_refl rest)
  have hlhs : ((H (afterBlock (x (k + 1)) (x k) (i.val + 1)) : EReal) + f i (x (k + 1) i) +
      ((ν / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal)) + rest =
      ((H (afterBlock (x (k + 1)) (x k) (i.val + 1)) : EReal) + (f i (x (k + 1) i) + rest)) +
        ((ν / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal) := by ac_rfl
  have hrhs : ((H (afterBlock (x (k + 1)) (x k) i.val) : EReal) + f i (x k i)) + rest =
      (H (afterBlock (x (k + 1)) (x k) i.val) : EReal) + (f i (x k i) + rest) := by ac_rfl
  rwa [hlhs, hrhs] at hadd

/-- Multi-block monotone descent: every Gauss–Seidel block update with convex differentiable
kernels decreases `multiBlockCompositeObj f H`, and across a full sweep `Φ(x^{k+1}) ≤ Φ(x^k)`. -/
theorem multiBlock_monotone_descent {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hφ_conv : ∀ i k, ConvexOn ℝ Set.univ (φ i k))
    (hφ_diff : ∀ i k, DifferentiableAt ℝ (φ i k) (x k i)) (k : ℕ) :
    (∀ i : Fin n,
        multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) (i.val + 1))) ≤
          multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) i.val))) ∧
      multiBlockCompositeObj f H (WithLp.toLp 2 (x (k + 1))) ≤
        multiBlockCompositeObj f H (WithLp.toLp 2 (x k)) := by
  have hsingle : ∀ i : Fin n,
      multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) (i.val + 1))) ≤
        multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) i.val)) := by
    intro i
    have h := multiBlock_step_decrease hseq (strongConvexOn_zero.mpr (hφ_conv i k)) (hφ_diff i k)
    simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using h
  refine ⟨hsingle, ?_⟩
  have hchain : ∀ m : ℕ, m ≤ n →
      multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) m)) ≤
        multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) 0)) := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact (hsingle ⟨m, hm⟩).trans (ih (Nat.le_of_succ_le hm))
  simpa only [afterBlock_self, afterBlock_zero] using hchain n le_rfl

/-- Multi-block sufficient decrease: under uniform positive strong convexity `0 < ν_min ≤ ν i k`,
there exists `ρ > 0` (namely `ν_min / 2`) such that `Φ(x^{k+1}) + ρ ‖x^k - x^{k+1}‖² ≤ Φ(x^k)`
for all `k : ℕ`. -/
theorem multiBlock_sufficient_decrease {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν : Fin n → ℕ → ℝ} {ν_min : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k, DifferentiableAt ℝ (φ i k) (x k i))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k) :
    ∃ ρ > (0 : ℝ), ∀ k : ℕ,
      multiBlockCompositeObj f H (WithLp.toLp 2 (x (k + 1))) +
        ((ρ * ‖WithLp.toLp 2 (x k) - WithLp.toLp 2 (x (k + 1))‖ ^ 2 : ℝ) : EReal) ≤
        multiBlockCompositeObj f H (WithLp.toLp 2 (x k)) := by
  refine ⟨ν_min / 2, half_pos hν_pos, fun k ↦ ?_⟩
  have hprefix : ∀ m : ℕ, m ≤ n →
      multiBlockCompositeObj f H (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) m)) +
        ((ν_min / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m),
          ‖x (k + 1) j - x k j‖ ^ 2 : ℝ) : EReal) ≤
        multiBlockCompositeObj f H (WithLp.toLp 2 (x k)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [afterBlock_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
        mul_zero, EReal.coe_zero, add_zero, le_rfl]
    | succ m ih =>
      let i : Fin n := ⟨m, hm⟩
      have hstep := multiBlock_step_decrease hseq ((hφ_sc i k).mono (hν_bd i k)) (hφ_diff i k)
      have hprev := ih (Nat.le_of_succ_le hm)
      let S_m : ℝ := ν_min / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m),
        ‖x (k + 1) j - x k j‖ ^ 2
      have hset : Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
      have hi_not : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < m) := by
        simp [i]
      have hsum_eq : ν_min / 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1),
          ‖x (k + 1) j - x k j‖ ^ 2 =
          ν_min / 2 * ‖x (k + 1) i - x k i‖ ^ 2 + S_m := by
        rw [hset, Finset.sum_insert hi_not, mul_add]
      rw [hsum_eq, EReal.coe_add, ← add_assoc]
      have hadd := add_le_add hstep (le_refl (S_m : EReal))
      have hreassoc : (multiBlockCompositeObj f H
          (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) (m + 1))) +
          ((ν_min / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal)) + (S_m : EReal) =
          multiBlockCompositeObj f H
            (WithLp.toLp 2 (afterBlock (x (k + 1)) (x k) (m + 1))) +
            ((ν_min / 2 * ‖x (k + 1) i - x k i‖ ^ 2 : ℝ) : EReal) + (S_m : EReal) := by
        ac_rfl
      rw [hreassoc] at hadd
      exact hadd.trans hprev
  have hn := hprefix n le_rfl
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j; simp
  have hnorm : ‖WithLp.toLp 2 (x k) - WithLp.toLp 2 (x (k + 1))‖ ^ 2 =
      ∑ j : Fin n, ‖x (k + 1) j - x k j‖ ^ 2 := by
    have hsub : WithLp.toLp 2 (x k) - WithLp.toLp 2 (x (k + 1)) =
        WithLp.toLp 2 (fun j ↦ x k j - x (k + 1) j) := rfl
    rw [hsub, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [norm_sub_rev]
  simpa only [afterBlock_self, hfilt, ← hnorm] using hn

/-- Finiteness of each block update in `IsMultiBlockBregmanAMSeq`: if every `f i` has a nonempty
effective domain, then `f i (x (k + 1) i) ≠ ⊤` for all `k` and `i`. -/
theorem multiBlock_step_ne_top {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤) (k : ℕ) (i : Fin n) :
    f i (x (k + 1) i) ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hf_dom i
  have hmin := (hseq k i) (Set.mem_univ u₀)
  change (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i (x (k + 1) i)) : EReal) +
      f i (x (k + 1) i) + (bregmanDivergence (φ i k) (x (k + 1) i) (x k i) : EReal) ≤
      (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i u₀) : EReal) +
      f i u₀ + (bregmanDivergence (φ i k) u₀ (x k i) : EReal) at hmin
  intro htop
  have hrhs : (H (Function.update (afterBlock (x (k + 1)) (x k) i.val) i u₀) : EReal) +
      f i u₀ + (bregmanDivergence (φ i k) u₀ (x k i) : EReal) ≠ ⊤ :=
    EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hu₀) (EReal.coe_ne_top _)
  rw [htop, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hmin
  exact hrhs hmin

/-- Difference form of `multiBlock_sufficient_decrease` in `ℝ` along finite iterates `k ≥ 1`. -/
theorem multiBlock_sufficient_decrease_toReal {H : (∀ i, E i) → ℝ} {f : ∀ i, E i → EReal}
    {φ : ∀ i, ℕ → E i → ℝ} {ν : Fin n → ℕ → ℝ} {ν_min : ℝ} {x : ℕ → ∀ i, E i}
    (hseq : IsMultiBlockBregmanAMSeq H f φ x)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hf_dom : ∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤)
    (hφ_sc : ∀ i k, StrongConvexOn Set.univ (ν i k) (φ i k))
    (hφ_diff : ∀ i k, DifferentiableAt ℝ (φ i k) (x k i))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ i k, ν_min ≤ ν i k) :
    ∃ ρ > (0 : ℝ), ∀ k ≥ 1,
      ρ * ‖WithLp.toLp 2 (x k) - WithLp.toLp 2 (x (k + 1))‖ ^ 2 ≤
        (multiBlockCompositeObj f H (WithLp.toLp 2 (x k))).toReal -
          (multiBlockCompositeObj f H (WithLp.toLp 2 (x (k + 1)))).toReal := by
  obtain ⟨ρ, hρ_pos, hdesc⟩ := multiBlock_sufficient_decrease hseq hφ_sc hφ_diff hν_pos hν_bd
  refine ⟨ρ, hρ_pos, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ht1 : multiBlockCompositeObj f H (WithLp.toLp 2 (x (m + 1))) ≠ ⊤ :=
    (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦
      multiBlock_step_ne_top hseq hf_dom m i
  have ht2 : multiBlockCompositeObj f H (WithLp.toLp 2 (x (m + 1 + 1))) ≠ ⊤ :=
    (multiBlockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦
      multiBlock_step_ne_top hseq hf_dom (m + 1) i
  have hb1 := multiBlockCompositeObj_ne_bot (H := H) hf_bot (WithLp.toLp 2 (x (m + 1)))
  have hb2 := multiBlockCompositeObj_ne_bot (H := H) hf_bot (WithLp.toLp 2 (x (m + 1 + 1)))
  have hdk := hdesc (m + 1)
  rw [← EReal.coe_toReal ht2 hb2, ← EReal.coe_toReal ht1 hb1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hdk
  linarith

end MultiBlockScheme

section MultiBlockCalculus

variable {n : ℕ} {E : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma sum_innerSL_proj_comp_single (v : ∀ i, E i) (i : Fin n) :
    (∑ j : Fin n, (innerSL ℝ (v j)).comp (.proj (R := ℝ) (φ := E) j)).comp
        (ContinuousLinearMap.single ℝ E i) =
      innerSL ℝ (v i) := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, inner_zero_right])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same]

omit [∀ i, InnerProductSpace ℝ (E i)] in
private lemma tendsto_sum_pi_lsc_components {f : ∀ i, E i → EReal}
    {u : ℕ → ∀ i, E i} {x : ∀ i, E i}
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hfu_top : ∀ m i, f i (u m i) ≠ ⊤) (hfx_top : ∀ i, f i (x i) ≠ ⊤)
    (hu : Tendsto u atTop (𝓝 x))
    (hsum : Tendsto (fun m ↦ (∑ i : Fin n, f i (u m i)).toReal) atTop
      (𝓝 (∑ i : Fin n, f i (x i)).toReal)) (i : Fin n) :
    Tendsto (fun m ↦ (f i (u m i)).toReal) atTop (𝓝 (f i (x i)).toReal) := by
  have hsum_m : ∀ m, (∑ j : Fin n, f j (u m j)).toReal = ∑ j : Fin n, (f j (u m j)).toReal :=
    fun m ↦ sum_ereal_toReal (fun j ↦ hf_bot j _) (fun j ↦ hfu_top m j)
  have hsum_x : (∑ j : Fin n, f j (x j)).toReal = ∑ j : Fin n, (f j (x j)).toReal :=
    sum_ereal_toReal (fun j ↦ hf_bot j _) hfx_top
  have hsum_real : Tendsto (fun m ↦ ∑ j : Fin n, (f j (u m j)).toReal) atTop
      (𝓝 (∑ j : Fin n, (f j (x j)).toReal)) := by
    simpa only [hsum_m, hsum_x] using hsum
  have hlsc_j : ∀ j : Fin n, ∀ δ > (0 : ℝ), ∀ᶠ m in atTop,
      (f j (x j)).toReal - δ < (f j (u m j)).toReal := fun j δ hδ ↦ by
    have hlt : (((f j (x j)).toReal - δ : ℝ) : EReal) < f j (x j) := by
      conv_rhs => rw [← EReal.coe_toReal (hfx_top j) (hf_bot j _)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [((continuous_apply j).tendsto x |>.comp hu).eventually
      (hf_lsc j (x j) _ hlt)] with m hm
    exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hfu_top m j) (hf_bot j _)])
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow := hlsc_j i ε hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 i.pos
  have hδ : 0 < ε / (2 * (n : ℝ)) := by positivity
  have hother : ∀ᶠ m in atTop,
      ∀ j ∈ Finset.univ.erase i, (f j (x j)).toReal - ε / (2 * (n : ℝ)) < (f j (u m j)).toReal :=
    (Filter.eventually_all_finset (Finset.univ.erase i)).2 fun j _ ↦ hlsc_j j _ hδ
  have hdist : ∀ᶠ m in atTop,
      dist (∑ j : Fin n, (f j (u m j)).toReal) (∑ j : Fin n, (f j (x j)).toReal) < ε / 2 :=
    eventually_atTop.2 ((Metric.tendsto_atTop.1 hsum_real) (ε / 2) (half_pos hε))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlow.and (hother.and hdist))
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨hi_low, hrest, htot⟩ := hM m hm
  have hrest_sum : ∑ j ∈ Finset.univ.erase i, ((f j (x j)).toReal - ε / (2 * (n : ℝ))) ≤
      ∑ j ∈ Finset.univ.erase i, (f j (u m j)).toReal :=
    Finset.sum_le_sum fun j hj ↦ (hrest j hj).le
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  have hconst_sum : ∑ _j ∈ Finset.univ.erase i, (ε / (2 * (n : ℝ))) ≤ ε / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.erase i).card : ℝ) * (ε / (2 * (n : ℝ)))
        ≤ (n : ℝ) * (ε / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard hδ.le
      _ = ε / 2 := by field_simp [hn_pos.ne']
  have hsub_sum : (∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal) - ε / 2 ≤
      ∑ j ∈ Finset.univ.erase i, (f j (u m j)).toReal := by
    rw [Finset.sum_sub_distrib] at hrest_sum
    linarith
  have hsplit_m : ∑ j : Fin n, (f j (u m j)).toReal =
      (f i (u m i)).toReal + ∑ j ∈ Finset.univ.erase i, (f j (u m j)).toReal :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (f j (u m j)).toReal) (Finset.mem_univ i)).symm
  have hsplit_x : ∑ j : Fin n, (f j (x j)).toReal =
      (f i (x i)).toReal + ∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (f j (x j)).toReal) (Finset.mem_univ i)).symm
  rw [Real.dist_eq, abs_lt] at htot ⊢
  rw [hsplit_m, hsplit_x] at htot
  exact ⟨by linarith, by linarith⟩

private lemma frechetSubdiff_sum_pi_proj {f : ∀ i, E i → EReal} {x : ∀ i, E i}
    {η : (∀ i, E i) →L[ℝ] ℝ} (hf_bot : ∀ i a, f i a ≠ ⊥)
    (hη : η ∈ VariationalAnalysis.frechetSubdiff (fun v : ∀ i, E i ↦ ∑ i : Fin n, f i (v i)) x)
    (i : Fin n) :
    η.comp (ContinuousLinearMap.single ℝ E i) ∈ VariationalAnalysis.frechetSubdiff (f i) (x i) := by
  have hsum_top : (∑ j : Fin n, f j (x j)) ≠ ⊤ := hη.2.1
  have hfx_top : ∀ j : Fin n, f j (x j) ≠ ⊤ :=
    (sum_ereal_ne_top_iff (fun j ↦ hf_bot j (x j))).1 hsum_top
  have hsum_toReal : (∑ j : Fin n, f j (x j)).toReal = ∑ j : Fin n, (f j (x j)).toReal :=
    sum_ereal_toReal (fun j ↦ hf_bot j _) hfx_top
  refine ⟨hf_bot i (x i), hfx_top i, fun ε hε ↦ ?_⟩
  have hcont : Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
    conv_rhs => rw [← Function.update_eq_self i x]
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact tendsto_id
    · simp [Function.update_of_ne hj]
  filter_upwards [hcont.eventually (hη.2.2 ε hε)] with a ha
  have hsub : Function.update x i a - x = ContinuousLinearMap.single ℝ E i (a - x i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hnorm : ‖Function.update x i a - x‖ = ‖a - x i‖ := by
    rw [hsub]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (a - x i))]
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simpa using norm_le_pi_norm (ContinuousLinearMap.single ℝ E i (a - x i)) i
  rw [hnorm, hsub, hsum_toReal, sum_ereal_update] at ha
  rcases eq_or_ne (f i a) ⊤ with hfa | hfa
  · rw [hfa]; exact le_top
  · have hrest_top : (∑ j ∈ Finset.univ.erase i, f j (x j)) ≠ ⊤ :=
      Finset.sum_induction (fun j ↦ f j (x j)) (· ≠ ⊤)
        (fun _ _ ha hb ↦ EReal.add_ne_top ha hb) EReal.zero_ne_top fun j _ ↦ hfx_top j
    have hrest_bot : (∑ j ∈ Finset.univ.erase i, f j (x j)) ≠ ⊥ :=
      Finset.sum_induction (fun j ↦ f j (x j)) (· ≠ ⊥)
        (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) EReal.zero_ne_bot fun j _ ↦ hf_bot j _
    have hrest_eq : (∑ j ∈ Finset.univ.erase i, f j (x j)) =
        ((∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal]
      exact Finset.sum_congr rfl fun j _ ↦ (EReal.coe_toReal (hfx_top j) (hf_bot j _)).symm
    have hsplit_x : ∑ j : Fin n, (f j (x j)).toReal =
        (f i (x i)).toReal + ∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (f j (x j)).toReal) (Finset.mem_univ i)).symm
    rw [hrest_eq, ← EReal.coe_toReal hfa (hf_bot i a), ← EReal.coe_add, EReal.coe_le_coe_iff,
      hsplit_x] at ha
    rw [← EReal.coe_toReal hfa (hf_bot i a), EReal.coe_le_coe_iff]
    change (f i (x i)).toReal + η (ContinuousLinearMap.single ℝ E i (a - x i)) - ε * ‖a - x i‖ ≤
      (f i a).toReal
    linarith

/-- Exact finite-product characterization of `VariationalAnalysis.limitingSubdiff` for a separable
sum of proper lower semicontinuous functionals. -/
theorem mem_limitingSubdiff_sum_pi_iff {f : ∀ i, E i → EReal} {x : ∀ i, E i}
    {ζ : (∀ i, E i) →L[ℝ] ℝ} (hf_bot : ∀ i a, f i a ≠ ⊥)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i)) :
    ζ ∈ VariationalAnalysis.limitingSubdiff (fun v : ∀ i, E i ↦ ∑ i : Fin n, f i (v i)) x ↔
      ∀ i : Fin n, ζ.comp (ContinuousLinearMap.single ℝ E i) ∈
        VariationalAnalysis.limitingSubdiff (f i) (x i) := by
  constructor
  · rintro ⟨_, hsum_top, u, η, hmem, hu, hval, hη⟩ i
    have hfx_top : ∀ j, f j (x j) ≠ ⊤ :=
      (sum_ereal_ne_top_iff (fun j ↦ hf_bot j (x j))).1 hsum_top
    have hfu_top : ∀ m j, f j (u m j) ≠ ⊤ := fun m ↦
      (sum_ereal_ne_top_iff (fun j ↦ hf_bot j (u m j))).1 (hmem m).2.1
    have hval_i := tendsto_sum_pi_lsc_components hf_bot hf_lsc hfu_top hfx_top hu hval i
    have hc : Continuous (fun ω : (∀ j, E j) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.single ℝ E i)) :=
      ((ContinuousLinearMap.compL ℝ (E i) (∀ j, E j) ℝ).flip
        (ContinuousLinearMap.single ℝ E i)).continuous
    exact ⟨hf_bot i (x i), hfx_top i, fun m ↦ u m i,
      fun m ↦ (η m).comp (ContinuousLinearMap.single ℝ E i),
      fun m ↦ frechetSubdiff_sum_pi_proj hf_bot (hmem m) i,
      ((continuous_apply i).tendsto x).comp hu, hval_i, (hc.tendsto ζ).comp hη⟩
  · intro h
    have hprod := VariationalAnalysis.mem_limitingSubdiff_sum_pi h
    have heq : (∑ i : Fin n, (ζ.comp (ContinuousLinearMap.single ℝ E i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) = ζ := by
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      simpa using ContinuousLinearMap.sum_comp_single ℝ E ζ v
    rwa [heq] at hprod

/-- Exact limiting-subdifferential characterization of `multiBlockCompositeObj f H` at `x` when
`H` is `C¹` at `x` with partial gradients `g i x`. -/
theorem mem_limitingSubdiff_multiBlock_iff {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {x v : ∀ i, E i}
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ContDiffAt ℝ 1 H x)
    (hH_grad : HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i x)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) x) :
    (∑ i : Fin n, (innerSL ℝ (v i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
        (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i) ∈
        VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) (WithLp.toLp 2 x) ↔
      ∀ i : Fin n, innerSL ℝ (v i - g i x) ∈ VariationalAnalysis.limitingSubdiff (f i) (x i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ E
  have hobj_eq : multiBlockCompositeObj f H =
      (fun p : ∀ i, E i ↦ (∑ i : Fin n, f i (p i)) + (H p : EReal)) ∘ e := by
    ext p
    simp only [Function.comp_apply, multiBlockCompositeObj_def, e]
    change (H p.ofLp : EReal) + ∑ i, f i (p i) = (∑ i, f i (p.ofLp i)) + (H p.ofLp : EReal)
    rw [add_comm]
  rw [hobj_eq, VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e]
  change _ ∈ VariationalAnalysis.limitingSubdiff
    (fun p : ∀ i, E i ↦ (∑ i : Fin n, f i (p i)) + (H p : EReal)) x ↔ _
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hH_c1,
    hH_grad.fderiv, mem_limitingSubdiff_sum_pi_iff hf_bot hf_lsc]
  refine forall_congr' fun i ↦ ?_
  have hproj : ((∑ j : Fin n, (innerSL ℝ (v j)).comp (.proj (R := ℝ) (φ := E) j)) -
      (∑ j : Fin n, (innerSL ℝ (g j x)).comp (.proj (R := ℝ) (φ := E) j))).comp
      (ContinuousLinearMap.single ℝ E i) = innerSL ℝ (v i - g i x) := by
    rw [ContinuousLinearMap.sub_comp, sum_innerSL_proj_comp_single,
      sum_innerSL_proj_comp_single]
    ext w; simp
  rw [hproj]

/-- Multi-block limiting critical-point characterization when `H` is `C¹` at `x_star` and each
`f i` is proper lower semicontinuous: `0 ∈ ∂Φ(x_star)` if and only if `-g i x_star ∈ ∂f_i(x_star i)`
for every `i : Fin n`. -/
theorem zero_mem_limitingSubdiff_multiBlock_iff {f : ∀ i, E i → EReal} {H : (∀ i, E i) → ℝ}
    {g : ∀ i, (∀ j, E j) → E i} {x_star : ∀ i, E i}
    (hf_bot : ∀ i a, f i a ≠ ⊥) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_c1 : ContDiffAt ℝ 1 H x_star)
    (hH_grad : HasFDerivAt H
      (∑ i : Fin n, (innerSL ℝ (g i x_star)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) x_star) :
    (0 : PiLp 2 E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) (WithLp.toLp 2 x_star) ↔
      ∀ i : Fin n, innerSL ℝ (-g i x_star) ∈
        VariationalAnalysis.limitingSubdiff (f i) (x_star i) := by
  have h0 := mem_limitingSubdiff_multiBlock_iff (v := fun _ ↦ 0) hf_bot hf_lsc hH_c1 hH_grad
  have hclm : (∑ i : Fin n, (innerSL ℝ (0 : E i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ E : PiLp 2 E →L[ℝ] ∀ i, E i) = 0 := by
    ext p; simp
  rw [hclm] at h0
  simpa only [zero_sub] using h0

end MultiBlockCalculus

end Papers.arxiv_1605_08290
