module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Symmetric Functions and Power-Sum Symmetric Series

This module formalizes Section 1.2 of Darij Grinberg, *Generalized Whitney formulas for broken
circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`), establishing sequence partitions,
locally finite formal sums and products in the formal power series ring
$\mathbf{k}[[x_1, x_2, \ldots]]$ modeled on `MvPowerSeries ℕ+ k`, the subalgebra $\Lambda$ of
bounded-degree symmetric formal power series, and the power-sum symmetric functions $p_n$ and
$p_\lambda$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.SeqPartition`: weakly decreasing eventually-zero sequences
  $\lambda : \mathbb{N}_+ \to \mathbb{N}$, with `SeqPartition.empty`, `SeqPartition.ofDescList`,
  `SeqPartition.ofDescList_append_replicate_zero`, `exists_pos_descList_of_seqPartition`, and
  `seqPartitionEquivSigmaNatPartition`.
- `Papers.arxiv_1604_03063.IsCoeffFinite`, `Papers.arxiv_1604_03063.formalSum`: locally finite
  families in `MvPowerSeries ℕ+ k`, topological convergence (`hasSum_formalSum_iff`,
  `IsCoeffFinite.hasSum_formalSum`, `IsCoeffFinite.tsum_eq_formalSum`), and manipulation API
  (`formalSum_congr`, `formalSum_equiv`, `formalSum_subtype_ite`, `formalSum_smul_left`,
  `formalSum_finset_sum_comm`, `prod_fin_formalSum`).
- `Papers.arxiv_1604_03063.IsBoundedDegree`, `Papers.arxiv_1604_03063.IsSymmetricSeries`,
  `Papers.arxiv_1604_03063.symmetricFunctions`: the subalgebra $\Lambda \subseteq
  \mathbf{k}[[x_1, x_2, \ldots]]$ of symmetric bounded-degree formal power series.
- `Papers.arxiv_1604_03063.powerSum`, `Papers.arxiv_1604_03063.powerSumSeq`: power-sum symmetric
  functions $p_n$ and $p_\lambda$, membership in `symmetricFunctions k`, `powerSumSeq_ofDescList`,
  `hasProd_powerSum_seqPartition`, `map_powerSum`, `map_powerSumSeq`, and witness
  `powerSumSeq_two_one_ne_three_int`.

## Source correspondence

In `chromatic.tex` (Section 1.2):

- Section 1.2, partitions (`chromatic.tex:293–318`): `SeqPartition`, `SeqPartition.empty`,
  `SeqPartition.ofDescList`, `SeqPartition.ofDescList_append_replicate_zero`,
  `exists_pos_descList_of_seqPartition`, `seqPartitionEquivSigmaNatPartition`.
- Section 1.2, formal power series topology and $\Lambda$ (`chromatic.tex:319–351`):
  `IsCoeffFinite`, `formalSum`, `hasSum_formalSum_iff`, `IsCoeffFinite.hasSum_formalSum`,
  `IsBoundedDegree`, `IsSymmetricSeries`, `symmetricFunctions`.
- Definition 1.3 (`def.powersum`, `chromatic.tex:353–366`):
  `powerSum`, `powerSum_zero`, `powerSum_of_pos`, `isCoeffFinite_X_pow`, `coeff_powerSum_of_pos`,
  `powerSum_mem_symmetricFunctions`, `map_powerSum`.
- Definition 1.4 (`def.powersum2`, `chromatic.tex:368–388`):
  `powerSumSeq`, `finite_mulSupport_powerSum_seqPartition`,
  `hasProd_powerSum_seqPartition`, `powerSumSeq_empty`, `powerSumSeq_ofDescList`,
  `powerSumSeq_mem_symmetricFunctions`, `map_powerSumSeq`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Sequence partitions -/

/-- A partition modeled as an antitone sequence $\lambda : \mathbb{N}_+ \to \mathbb{N}$ that
is eventually zero. -/
@[ext]
structure SeqPartition where
  /-- Underlying sequence $\mathbb{N}_+ \to \mathbb{N}$ of parts, indexed starting at $1$. -/
  toFun : ℕ+ → ℕ
  /-- Parts are weakly decreasing: $i \le j \implies \lambda_j \le \lambda_i$. -/
  antitone' : Antitone toFun
  /-- Eventually all entries vanish: $\exists N,\, \forall i \ge N,\, \lambda_i = 0$. -/
  eventually_zero' : ∃ N : ℕ+, ∀ i : ℕ+, N ≤ i → toFun i = 0

namespace SeqPartition

/-- Coercion of a sequence partition to its underlying function $\mathbb{N}_+ \to \mathbb{N}$. -/
instance instCoeFun : CoeFun SeqPartition (fun _ ↦ ℕ+ → ℕ) := ⟨SeqPartition.toFun⟩

/-- A sequence partition is antitone. -/
theorem antitone (μ : SeqPartition) : Antitone μ := μ.antitone'

/-- Every sequence partition vanishes from some positive index onward. -/
theorem eventually_zero (μ : SeqPartition) : ∃ N : ℕ+, ∀ i : ℕ+, N ≤ i → μ i = 0 :=
  μ.eventually_zero'

/-- The empty sequence partition $(0, 0, 0, \ldots)$. -/
def empty : SeqPartition where
  toFun _ := 0
  antitone' _ _ _ := le_rfl
  eventually_zero' := ⟨1, fun _ _ ↦ rfl⟩

theorem empty_def : empty = ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, ⟨1, fun _ _ ↦ rfl⟩⟩ := by rfl

@[simp, grind =] theorem empty_apply (i : ℕ+) : empty i = 0 := by rfl

/-- Inhabited instance on `SeqPartition` via `SeqPartition.empty`. -/
instance instInhabited : Inhabited SeqPartition := ⟨empty⟩

private theorem getD_zero_antitone_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Antitone (fun n : ℕ ↦ l.getD n 0) := fun a b hab ↦ by
  dsimp only
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases hb : b < l.length
    · have ha : a < l.length := lt_trans hlt hb
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
      exact List.pairwise_iff_getElem.mp hl a b ha hb hlt
    · rw [List.getD_eq_default _ _ (not_lt.mp hb)]; exact Nat.zero_le _

/-- Construct a `SeqPartition` from a weakly decreasing list of natural numbers by indexing from $1$
and padding with trailing zeros. -/
def ofDescList (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) : SeqPartition where
  toFun i := l.getD (i.1 - 1) 0
  antitone' _ _ hij := getD_zero_antitone_of_pairwise hl (Nat.sub_le_sub_right hij 1)
  eventually_zero' := ⟨⟨l.length + 1, Nat.succ_pos _⟩, fun _ hi ↦
    List.getD_eq_default l 0 (Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hi))⟩

theorem ofDescList_def (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    (ofDescList l hl : ℕ+ → ℕ) = fun i ↦ l.getD (i.1 - 1) 0 := by rfl

@[simp, grind =] theorem ofDescList_apply (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (i : ℕ+) :
    ofDescList l hl i = l.getD (i.1 - 1) 0 := by rfl

@[simp, grind =] theorem ofDescList_nil : ofDescList [] List.Pairwise.nil = empty := by ext; simp

/-- Appending $k$ trailing zeros to a weakly decreasing list preserves `Pairwise (· ≥ ·)`. -/
theorem pairwise_append_replicate_zero {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    (l ++ List.replicate k 0).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨hl, ?_, fun a _ _ hb ↦ by rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le a⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun _ hx ↦ by rw [(List.mem_replicate.mp hx).2], ih⟩

/-- Trailing zeros in a weakly decreasing list do not change the resulting `SeqPartition`. -/
@[simp]
theorem ofDescList_append_replicate_zero (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (k : ℕ)
    (hlk : (l ++ List.replicate k 0).Pairwise (· ≥ ·) := pairwise_append_replicate_zero hl k) :
    ofDescList (l ++ List.replicate k 0) hlk = ofDescList l hl := by
  ext i; simp only [ofDescList_apply]
  by_cases hi : i.1 - 1 < l.length
  · rw [List.getD_append _ _ _ _ hi]
  · have hge : l.length ≤ i.1 - 1 := not_lt.mp hi
    rw [List.getD_append_right _ _ _ _ hge, List.getD_eq_default l 0 hge]
    by_cases hi' : i.1 - 1 - l.length < k
    · exact List.getD_replicate 0 hi'
    · rw [List.getD_eq_default _ 0 (by simpa using not_lt.mp hi')]

/-- The canonical list of positive parts of a `SeqPartition` in weakly decreasing order. -/
noncomputable def toPosDescList (μ : SeqPartition) : List ℕ :=
  let N := Classical.choose μ.eventually_zero
  ((List.range (N.1 - 1)).map fun k ↦ μ k.succPNat).filter (0 < ·)

private theorem toPosDescList_eq_of_bound (μ : SeqPartition) (M : ℕ)
    (hM : ∀ i : ℕ+, M < i.1 → μ i = 0) :
    ((List.range M).map fun k ↦ μ k.succPNat).filter (0 < ·) = μ.toPosDescList := by
  let N := Classical.choose μ.eventually_zero
  have hN_spec : ∀ i : ℕ+, N ≤ i → μ i = 0 := Classical.choose_spec μ.eventually_zero
  have hN : ∀ i : ℕ+, N.1 - 1 < i.1 → μ i = 0 := fun i hi ↦
    hN_spec i ((PNat.coe_le_coe N i).mp (Nat.le_of_pred_lt hi))
  suffices ∀ A B : ℕ, (∀ i : ℕ+, A < i.1 → μ i = 0) → (∀ i : ℕ+, B < i.1 → μ i = 0) → A ≤ B →
      ((List.range A).map fun k ↦ μ k.succPNat).filter (0 < ·) =
        ((List.range B).map fun k ↦ μ k.succPNat).filter (0 < ·) by
    rcases le_total M (N.1 - 1) with hle | hle
    · exact this M (N.1 - 1) hM hN hle
    · exact (this (N.1 - 1) M hN hM hle).symm
  intro A B hA _ hAB
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  rw [List.range_add, List.map_append, List.filter_append]
  have hzero : (((List.range d).map (A + ·)).map (fun k ↦ μ k.succPNat)).filter (0 < ·) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨_, ⟨j, _, rfl⟩, rfl⟩
    have hgt : A < ((A + j).succPNat : ℕ) := by rw [Nat.succPNat_coe]; omega
    simp [hA (A + j).succPNat hgt]
  rw [hzero, List.append_nil]

/-- The canonical positive-parts list of a sequence partition is weakly decreasing. -/
theorem toPosDescList_pairwise (μ : SeqPartition) : μ.toPosDescList.Pairwise (· ≥ ·) := by
  unfold toPosDescList; apply List.Pairwise.filter; rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} (hab : a < b) ↦ ?_) List.pairwise_lt_range
  exact μ.antitone ((PNat.coe_le_coe a.succPNat b.succPNat).mp (Nat.succ_le_succ hab.le))

/-- Every entry of `toPosDescList μ` is positive. -/
theorem toPosDescList_pos (μ : SeqPartition) : ∀ x ∈ μ.toPosDescList, 0 < x := fun _ hx ↦ by
  unfold toPosDescList at hx; simpa using (List.mem_filter.mp hx).2

private theorem filter_pos_eq_take_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    ∃ m ≤ l.length, l.filter (0 < ·) = l.take m ∧ ∀ k, m ≤ k → l.getD k 0 = 0 := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp, fun _ _ ↦ by simp⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have ht0 : ∀ x ∈ t, x = 0 := fun x hx ↦ Nat.eq_zero_of_le_zero (hl.1 x hx)
      refine ⟨0, Nat.zero_le _, ?_, fun k _ ↦ ?_⟩
      · simp only [List.take_zero]; rw [List.filter_eq_nil_iff]
        rintro x hx; rcases List.mem_cons.mp hx with rfl | hxt
        · simp
        · simp [ht0 x hxt]
      · cases k with
        | zero => simp
        | succ k =>
          by_cases hk : k < t.length
          · rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hk, ht0 _ (List.getElem_mem hk)]
          · rw [List.getD_cons_succ, List.getD_eq_default _ _ (not_lt.mp hk)]
    · obtain ⟨m, hm, hfilt, hzero⟩ := ih hl.2
      refine ⟨m + 1, Nat.succ_le_succ hm, by simp [ha, hfilt], fun k hk ↦ ?_⟩
      cases k with
      | zero => omega
      | succ k => simpa using hzero k (Nat.le_of_succ_le_succ hk)

@[simp]
theorem ofDescList_toPosDescList (μ : SeqPartition) :
    ofDescList μ.toPosDescList μ.toPosDescList_pairwise = μ := by
  let N := Classical.choose μ.eventually_zero
  have hN_spec : ∀ i : ℕ+, N ≤ i → μ i = 0 := Classical.choose_spec μ.eventually_zero
  let raw : List ℕ := (List.range N.1).map fun k ↦ μ k.succPNat
  have hraw_pw : raw.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} (hab : a < b) ↦ ?_) List.pairwise_lt_range
    exact μ.antitone ((PNat.coe_le_coe a.succPNat b.succPNat).mp (Nat.succ_le_succ hab.le))
  have hfilt_eq : raw.filter (0 < ·) = μ.toPosDescList :=
    toPosDescList_eq_of_bound μ N.1 fun i hi ↦ hN_spec i ((PNat.coe_le_coe N i).mp hi.le)
  obtain ⟨m, hm, htake, hzero⟩ := filter_pos_eq_take_of_pairwise hraw_pw
  ext i
  rw [ofDescList_apply, ← hfilt_eq]
  have hlen_raw : raw.length = N.1 := by simp [raw]
  by_cases hi : i.1 - 1 < m
  · have hi_filt : i.1 - 1 < (raw.filter (0 < ·)).length := by
      rw [htake, List.length_take_of_le hm]; exact hi
    rw [List.getD_eq_getElem _ _ hi_filt]
    simp only [htake, List.getElem_take, raw, List.getElem_map, List.getElem_range]
    change μ i.natPred.succPNat = μ i
    rw [PNat.succPNat_natPred]
  · have hge_m : m ≤ i.1 - 1 := not_lt.mp hi
    have hge_filt : (raw.filter (0 < ·)).length ≤ i.1 - 1 := by
      rw [htake, List.length_take_of_le hm]; exact hge_m
    rw [List.getD_eq_default _ 0 hge_filt]
    by_cases hiN : i.1 - 1 < N.1
    · have hz := hzero (i.1 - 1) hge_m
      rw [List.getD_eq_getElem _ _ (hlen_raw.symm ▸ hiN)] at hz
      simp only [raw, List.getElem_map, List.getElem_range] at hz
      change μ i.natPred.succPNat = 0 at hz
      rwa [PNat.succPNat_natPred, eq_comm] at hz
    · have hle : (N : ℕ) ≤ (i : ℕ) :=
        (not_lt.mp hiN).trans (Nat.sub_le (i : ℕ) 1)
      exact (hN_spec i ((PNat.coe_le_coe N i).mp hle)).symm

/-- Reconstructing `toPosDescList` from a weakly decreasing list of positive integers returns
that list unchanged. -/
theorem toPosDescList_ofDescList_of_pos (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (ofDescList l hl).toPosDescList = l := by
  have hbound : ∀ i : ℕ+, l.length < i.1 → ofDescList l hl i = 0 := fun i hi ↦ by
    rw [ofDescList_apply, List.getD_eq_default _ 0 (Nat.le_sub_one_of_lt hi)]
  rw [← toPosDescList_eq_of_bound (ofDescList l hl) l.length hbound]
  have hmap : ((List.range l.length).map fun k ↦ ofDescList l hl k.succPNat) = l := by
    apply List.ext_getElem (by simp)
    intro k _ hk₂
    simp only [List.getElem_map, List.getElem_range, ofDescList_apply]
    change l.getD (k + 1 - 1) 0 = l[k]
    rw [Nat.add_sub_cancel, List.getD_eq_getElem l 0 hk₂]
  rw [hmap, List.filter_eq_self]
  exact fun x hx ↦ by simpa using hpos x hx

end SeqPartition

/-- Every sequence partition corresponds to a unique weakly decreasing finite list of positive
integers. -/
theorem exists_pos_descList_of_seqPartition (μ : SeqPartition) :
    ∃! l : { l : List ℕ // l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x },
      SeqPartition.ofDescList l.1 l.2.1 = μ := by
  refine ⟨⟨μ.toPosDescList, μ.toPosDescList_pairwise, μ.toPosDescList_pos⟩,
    μ.ofDescList_toPosDescList, ?_⟩
  rintro ⟨l, hlpw, hlpos⟩ rfl
  ext1
  exact (SeqPartition.toPosDescList_ofDescList_of_pos l hlpw hlpos).symm

private def sigmaNatPartitionOfPosList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    Σ n : ℕ, n.Partition :=
  ⟨l.sum,
    { parts := ↑l
      parts_pos := fun {i} hi ↦ hpos i (Multiset.mem_coe.mp hi)
      parts_sum := Multiset.sum_coe l }⟩

private theorem sigmaNatPartition_mk_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (p₁ : n₁.Partition) (p₂ : n₂.Partition) (hp : p₁.parts = p₂.parts) :
    (⟨n₁, p₁⟩ : Σ n : ℕ, n.Partition) = ⟨n₂, p₂⟩ := by
  subst hn; congr 1; ext1; exact hp

/-- Canonical bijection between sequence partitions and $\Sigma n : \mathbb{N},\,
\mathrm{Partition}\, n$, matching finite multisets of positive integers with weakly decreasing
eventually-zero sequences. -/
noncomputable def seqPartitionEquivSigmaNatPartition : SeqPartition ≃ Σ n : ℕ, n.Partition where
  toFun μ := sigmaNatPartitionOfPosList μ.toPosDescList μ.toPosDescList_pos
  invFun p :=
    SeqPartition.ofDescList (p.2.parts.sort (· ≥ ·)) (Multiset.pairwise_sort p.2.parts (· ≥ ·))
  left_inv μ := by
    dsimp only [sigmaNatPartitionOfPosList]
    have hsort : Multiset.sort (↑μ.toPosDescList : Multiset ℕ) (· ≥ ·) = μ.toPosDescList := by
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self (· ≥ ·) μ.toPosDescList_pairwise
    have hcongr : ∀ (l₁ l₂ : List ℕ) (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)),
        l₁ = l₂ → SeqPartition.ofDescList l₁ h₁ = SeqPartition.ofDescList l₂ h₂ := by
      rintro l _ _ _ rfl; rfl
    rw [hcongr _ _ _ μ.toPosDescList_pairwise hsort]
    exact μ.ofDescList_toPosDescList
  right_inv := by
    rintro ⟨n, p⟩
    dsimp only
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
      p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    have hlist : (SeqPartition.ofDescList (p.parts.sort (· ≥ ·))
        (Multiset.pairwise_sort p.parts (· ≥ ·))).toPosDescList = p.parts.sort (· ≥ ·) :=
      SeqPartition.toPosDescList_ofDescList_of_pos _ _ hpos
    apply sigmaNatPartition_mk_eq
    · rw [hlist, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    · change ↑(SeqPartition.ofDescList (p.parts.sort (· ≥ ·)) _).toPosDescList = p.parts
      rw [hlist]
      exact Multiset.sort_eq p.parts (· ≥ ·)

@[simp] theorem seqPartitionEquivSigmaNatPartition_fst (μ : SeqPartition) :
    (seqPartitionEquivSigmaNatPartition μ).1 = μ.toPosDescList.sum := by rfl

@[simp] theorem seqPartitionEquivSigmaNatPartition_parts (μ : SeqPartition) :
    (seqPartitionEquivSigmaNatPartition μ).2.parts = ↑μ.toPosDescList := by rfl

@[simp] theorem seqPartitionEquivSigmaNatPartition_symm_apply (p : Σ n : ℕ, n.Partition) :
    seqPartitionEquivSigmaNatPartition.symm p =
      SeqPartition.ofDescList (p.2.parts.sort (· ≥ ·))
        (Multiset.pairwise_sort p.2.parts (· ≥ ·)) := by rfl

/-! ### 2. Locally-finite sums of formal power series in countably many variables -/

section FormalSum

/-- A family of formal power series in `MvPowerSeries ℕ+ k` is coefficientwise finitely supported
if for each monomial `m : ℕ+ →₀ ℕ`, only finitely many indices contribute a nonzero coefficient of
`m`. -/
def IsCoeffFinite {ι k : Type*} [Zero k] (F : ι → MvPowerSeries ℕ+ k) : Prop :=
  ∀ m : ℕ+ →₀ ℕ, (fun i ↦ F i m).HasFiniteSupport

theorem isCoeffFinite_def {ι k : Type*} [Zero k] (F : ι → MvPowerSeries ℕ+ k) :
    IsCoeffFinite F ↔ ∀ m : ℕ+ →₀ ℕ, (fun i ↦ F i m).HasFiniteSupport := by rfl

@[simp, grind =] theorem isCoeffFinite_iff {ι k : Type*} [Semiring k]
    {F : ι → MvPowerSeries ℕ+ k} :
    IsCoeffFinite F ↔ ∀ m : ℕ+ →₀ ℕ, (fun i ↦ MvPowerSeries.coeff m (F i)).HasFiniteSupport := by
  rfl

/-- Every family indexed by a finite type is coefficientwise finitely supported. -/
theorem isCoeffFinite_of_finite {ι k : Type*} [Finite ι] [Zero k]
    (F : ι → MvPowerSeries ℕ+ k) : IsCoeffFinite F := by
  rw [isCoeffFinite_def]; exact fun _ ↦ Set.toFinite _

/-- Coefficientwise formal sum of a family of formal power series in `MvPowerSeries ℕ+ k`,
evaluated at each monomial via `finsum`. -/
noncomputable def formalSum {ι k : Type*} [CommRing k] (F : ι → MvPowerSeries ℕ+ k) :
    MvPowerSeries ℕ+ k := fun m ↦ ∑ᶠ i : ι, MvPowerSeries.coeff m (F i)

theorem formalSum_def {ι k : Type*} [CommRing k] (F : ι → MvPowerSeries ℕ+ k) :
    formalSum F = fun m ↦ ∑ᶠ i : ι, MvPowerSeries.coeff m (F i) := by rfl

@[simp, grind =] theorem coeff_formalSum {ι k : Type*} [CommRing k] (F : ι → MvPowerSeries ℕ+ k)
    (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (formalSum F) = ∑ᶠ i : ι, MvPowerSeries.coeff m (F i) := by rfl

section TopologyBridge

open scoped MvPowerSeries.WithPiTopology

/-- Over a ring `k` with the discrete topology, a family `F : ι → MvPowerSeries ℕ+ k` is summable in
the product (coefficientwise) topology if and only if it is coefficientwise finitely supported. -/
theorem hasSum_formalSum_iff {ι k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    {F : ι → MvPowerSeries ℕ+ k} : IsCoeffFinite F ↔ Summable F := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff, isCoeffFinite_iff]
  exact forall_congr' fun _ ↦
    ⟨summable_of_hasFiniteSupport, Summable.hasFiniteSupport_of_discreteTopology _⟩

/-- A coefficientwise finitely supported family converges unconditionally to `formalSum F` in
`MvPowerSeries.WithPiTopology`. -/
theorem IsCoeffFinite.hasSum_formalSum {ι k : Type*} [CommRing k] [TopologicalSpace k]
    {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) : HasSum F (formalSum F) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; classical
  have hm : (Function.support fun i ↦ MvPowerSeries.coeff m (F i)).Finite :=
    isCoeffFinite_iff.mp hF m
  rw [coeff_formalSum, finsum_eq_sum _ hm]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rwa [hm.mem_toFinset, Function.mem_support, not_not] at hi

/-- Over a discrete base ring `k`, the topological sum `∑' i, F i` of a coefficientwise finitely
supported family equals `formalSum F`. -/
theorem IsCoeffFinite.tsum_eq_formalSum {ι k : Type*} [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k] {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) :
    (∑' i : ι, F i) = formalSum F := hF.hasSum_formalSum.tsum_eq

end TopologyBridge

/-- Pointwise equality of families gives equality of their `formalSum`s. -/
theorem formalSum_congr {ι k : Type*} [CommRing k] {F G : ι → MvPowerSeries ℕ+ k}
    (h : ∀ i, F i = G i) : formalSum F = formalSum G := by ext m; simp only [coeff_formalSum, h]

@[simp] theorem formalSum_zero {ι k : Type*} [CommRing k] :
    formalSum (fun _ : ι ↦ (0 : MvPowerSeries ℕ+ k)) = 0 := by ext; simp

/-- The `formalSum` over an empty index type is `0`. -/
theorem formalSum_of_isEmpty {ι k : Type*} [IsEmpty ι] [CommRing k]
    (F : ι → MvPowerSeries ℕ+ k) : formalSum F = 0 := by ext; simp [finsum_of_isEmpty]

/-- Reindexing a `formalSum` along an equivalence `e : ι ≃ ι'`. -/
theorem formalSum_equiv {ι ι' k : Type*} [CommRing k] (e : ι ≃ ι')
    (F : ι' → MvPowerSeries ℕ+ k) : formalSum (fun i ↦ F (e i)) = formalSum F := by
  ext m; rw [coeff_formalSum, coeff_formalSum]
  exact finsum_eq_of_bijective e e.bijective fun _ ↦ rfl

/-- Coefficientwise finite support is preserved under reindexing by an equivalence. -/
theorem isCoeffFinite_equiv {ι ι' k : Type*} [Zero k] (e : ι ≃ ι')
    {F : ι' → MvPowerSeries ℕ+ k} : IsCoeffFinite (fun i ↦ F (e i)) ↔ IsCoeffFinite F := by
  rw [isCoeffFinite_def, isCoeffFinite_def]
  refine forall_congr' fun m ↦ ?_
  change Function.HasFiniteSupport ((fun i ↦ F i m) ∘ e) ↔ _
  rw [Function.HasFiniteSupport, Function.HasFiniteSupport, Function.support_comp_eq_preimage]
  exact ⟨fun h ↦ by simpa using h.image e, fun h ↦ h.preimage e.injective.injOn⟩

/-- Filtering a `formalSum` over a subtype `{ i : ι // P i }` agrees with summing `if P i then F i
else 0` over all `i : ι`. -/
theorem formalSum_subtype_ite {ι k : Type*} [CommRing k] (P : ι → Prop) [DecidablePred P]
    (F : ι → MvPowerSeries ℕ+ k) :
    formalSum (fun x : { i : ι // P i } ↦ F x.1) =
      formalSum (fun i : ι ↦ if P i then F i else 0) := by
  ext m; simp only [coeff_formalSum]
  rw [finsum_subtype_eq_finsum_cond (f := fun i : ι ↦ MvPowerSeries.coeff m (F i)) P]
  refine finsum_congr fun i ↦ ?_
  rw [finsum_eq_if (p := P i) (x := MvPowerSeries.coeff m (F i))]; split_ifs <;> simp

/-- Filtering a coefficientwise finitely supported family by an `if`-predicate preserves
`IsCoeffFinite`. -/
theorem isCoeffFinite_subtype_ite {ι k : Type*} [CommRing k] (P : ι → Prop) [DecidablePred P]
    {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) :
    IsCoeffFinite (fun i : ι ↦ if P i then F i else 0) := by
  rw [isCoeffFinite_iff] at hF ⊢; intro m
  refine (hF m).subset fun i hi ↦ ?_
  simp only [Function.mem_support, ne_eq] at hi ⊢; split_ifs at hi <;> simp_all

/-- Restricting a coefficientwise finitely supported family to a subtype preserves
`IsCoeffFinite`. -/
theorem isCoeffFinite_subtype {ι k : Type*} [CommRing k] (P : ι → Prop)
    {F : ι → MvPowerSeries ℕ+ k} (hF : IsCoeffFinite F) :
    IsCoeffFinite (fun x : { i : ι // P i } ↦ F x.1) := by
  rw [isCoeffFinite_iff] at hF ⊢
  exact fun m ↦ (hF m).preimage Subtype.coe_injective.injOn

/-- Left multiplication by a fixed formal power series preserves `IsCoeffFinite`. -/
theorem isCoeffFinite_mul_left {ι k : Type*} [CommRing k] {F : ι → MvPowerSeries ℕ+ k}
    (hF : IsCoeffFinite F) (c : MvPowerSeries ℕ+ k) :
    IsCoeffFinite (fun i ↦ c * F i) := by
  classical
  have hF' := isCoeffFinite_iff.mp hF
  rw [isCoeffFinite_iff]; intro m
  refine ((Finset.antidiagonal m).biUnion fun p ↦ (hF' p.2).toFinset).finite_toSet.subset
    fun i hi ↦ ?_
  simp only [Function.mem_support, MvPowerSeries.coeff_mul] at hi
  obtain ⟨p, hp, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨p, hp, (hF' p.2).mem_toFinset.mpr (right_ne_zero_of_mul hpi)⟩)

/-- Multiplying a locally-finite `formalSum` on the left by any formal power series `c` distributes
termwise inside `formalSum`. -/
theorem formalSum_mul_left {ι k : Type*} [CommRing k] {F : ι → MvPowerSeries ℕ+ k}
    (hF : IsCoeffFinite F) (c : MvPowerSeries ℕ+ k) :
    c * formalSum F = formalSum (fun i ↦ c * F i) := by
  classical
  have hF' := isCoeffFinite_iff.mp hF
  ext m; rw [MvPowerSeries.coeff_mul, coeff_formalSum]
  let S : Finset ι := (Finset.antidiagonal m).biUnion fun p ↦ (hF' p.2).toFinset
  have h1 : ∀ p ∈ Finset.antidiagonal m,
      MvPowerSeries.coeff p.1 c * MvPowerSeries.coeff p.2 (formalSum F) =
        ∑ i ∈ S, MvPowerSeries.coeff p.1 c * MvPowerSeries.coeff p.2 (F i) := fun p hp ↦ by
    rw [coeff_formalSum, finsum_eq_sum_of_support_subset _ (s := S), Finset.mul_sum]
    exact fun i hi ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, (hF' p.2).mem_toFinset.mpr hi⟩)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; symm
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun i _ ↦ MvPowerSeries.coeff_mul m c (F i)
  · intro i hi; simp only [Function.mem_support, MvPowerSeries.coeff_mul] at hi
    obtain ⟨p, hp, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨p, hp, (hF' p.2).mem_toFinset.mpr (right_ne_zero_of_mul hpi)⟩)

/-- Scalar multiplication on the left of a locally-finite `formalSum` distributes inside. -/
theorem formalSum_smul_left {ι k : Type*} [CommRing k] {F : ι → MvPowerSeries ℕ+ k}
    (hF : IsCoeffFinite F) (r : k) : r • formalSum F = formalSum (fun i ↦ r • F i) := by
  simp only [MvPowerSeries.smul_eq_C_mul]; exact formalSum_mul_left hF (MvPowerSeries.C r)

/-- Swapping a `Finset.sum` with `formalSum` when each summand family is coefficientwise finitely
supported. -/
theorem formalSum_finset_sum_comm {ι β k : Type*} [CommRing k] (s : Finset β)
    (F : ι → β → MvPowerSeries ℕ+ k) (hF : ∀ b ∈ s, IsCoeffFinite (fun i ↦ F i b)) :
    (∑ b ∈ s, formalSum (fun i ↦ F i b)) = formalSum (fun i ↦ ∑ b ∈ s, F i b) := by
  ext m; simp only [map_sum, coeff_formalSum]
  exact sum_finsum_comm s (fun b i ↦ MvPowerSeries.coeff m (F i b)) fun b hb ↦
    isCoeffFinite_iff.mp (hF b hb) m

/-- Swapping a `finsum` over a `[Finite β]` index type with `formalSum`. -/
theorem formalSum_finsum_comm {ι β k : Type*} [Finite β] [CommRing k]
    (F : ι → β → MvPowerSeries ℕ+ k) (hF : ∀ b : β, IsCoeffFinite (fun i ↦ F i b)) :
    (∑ᶠ b : β, formalSum (fun i ↦ F i b)) = formalSum (fun i ↦ ∑ᶠ b : β, F i b) := by
  cases nonempty_fintype β; simp only [finsum_eq_sum_of_fintype]
  exact formalSum_finset_sum_comm Finset.univ F fun b _ ↦ hF b

/-- Pointwise pairwise products of two locally-finite families are locally finite. -/
theorem isCoeffFinite_mul_prod {ι₁ ι₂ k : Type*} [CommRing k]
    {F : ι₁ → MvPowerSeries ℕ+ k} {G : ι₂ → MvPowerSeries ℕ+ k}
    (hF : IsCoeffFinite F) (hG : IsCoeffFinite G) :
    IsCoeffFinite (fun p : ι₁ × ι₂ ↦ F p.1 * G p.2) := by
  classical
  have hF' := isCoeffFinite_iff.mp hF; have hG' := isCoeffFinite_iff.mp hG
  rw [isCoeffFinite_iff]; intro m
  refine ((Finset.antidiagonal m).biUnion
      fun q ↦ (hF' q.1).toFinset ×ˢ (hG' q.2).toFinset).finite_toSet.subset fun p hp ↦ ?_
  simp only [Function.mem_support, MvPowerSeries.coeff_mul] at hp
  obtain ⟨q, hq, hqp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_product.mpr
    ⟨(hF' q.1).mem_toFinset.mpr (left_ne_zero_of_mul hqp),
      (hG' q.2).mem_toFinset.mpr (right_ne_zero_of_mul hqp)⟩⟩)

/-- Distributivity of a binary product of locally-finite `formalSum`s. -/
theorem formalSum_mul_formalSum {ι₁ ι₂ k : Type*} [CommRing k]
    {F : ι₁ → MvPowerSeries ℕ+ k} {G : ι₂ → MvPowerSeries ℕ+ k}
    (hF : IsCoeffFinite F) (hG : IsCoeffFinite G) :
    formalSum F * formalSum G = formalSum (fun p : ι₁ × ι₂ ↦ F p.1 * G p.2) := by
  classical
  have hF' := isCoeffFinite_iff.mp hF; have hG' := isCoeffFinite_iff.mp hG
  ext m; rw [MvPowerSeries.coeff_mul, coeff_formalSum]
  let S : Finset (ι₁ × ι₂) :=
    (Finset.antidiagonal m).biUnion fun q ↦ (hF' q.1).toFinset ×ˢ (hG' q.2).toFinset
  have hterm : ∀ q ∈ Finset.antidiagonal m,
      MvPowerSeries.coeff q.1 (formalSum F) * MvPowerSeries.coeff q.2 (formalSum G) =
        ∑ p ∈ S, MvPowerSeries.coeff q.1 (F p.1) * MvPowerSeries.coeff q.2 (G p.2) := fun q hq ↦ by
    rw [coeff_formalSum, coeff_formalSum,
      finsum_eq_sum_of_support_subset _ (fun i hi ↦ (hF' q.1).mem_toFinset.mpr hi),
      finsum_eq_sum_of_support_subset _ (fun j hj ↦ (hG' q.2).mem_toFinset.mpr hj),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_subset (fun p hp ↦ Finset.mem_biUnion.mpr ⟨q, hq, hp⟩) fun p _ hp ↦ ?_
    rw [Finset.mem_product, (hF' q.1).mem_toFinset, (hG' q.2).mem_toFinset,
      Function.mem_support, Function.mem_support, not_and_or, not_not, not_not] at hp
    rcases hp with hp | hp <;> simp [hp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; symm
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun p _ ↦ MvPowerSeries.coeff_mul m (F p.1) (G p.2)
  · intro p hp; simp only [Function.mem_support, MvPowerSeries.coeff_mul] at hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_product.mpr
      ⟨(hF' q.1).mem_toFinset.mpr (left_ne_zero_of_mul hqp),
        (hG' q.2).mem_toFinset.mpr (right_ne_zero_of_mul hqp)⟩⟩)

private def finSuccFunEquiv {ι : Type*} (r : ℕ) : (Fin (r + 1) → ι) ≃ ι × (Fin r → ι) where
  toFun s := (s 0, fun i ↦ s i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

@[simp] private theorem finSuccFunEquiv_apply {ι : Type*} (r : ℕ) (s : Fin (r + 1) → ι) :
    finSuccFunEquiv r s = (s 0, fun i ↦ s i.succ) := rfl

/-- Product of `r` locally-finite `formalSum`s over `Fin r` has coefficientwise finite support. -/
theorem prod_fin_formalSum_isCoeffFinite {ι k : Type*} [CommRing k] {r : ℕ}
    {F : Fin r → ι → MvPowerSeries ℕ+ k} (hF : ∀ i : Fin r, IsCoeffFinite (F i)) :
    IsCoeffFinite (fun s : Fin r → ι ↦ ∏ i : Fin r, F i (s i)) := by
  induction r with
  | zero => exact isCoeffFinite_of_finite _
  | succ r ih =>
    rw [← isCoeffFinite_equiv (finSuccFunEquiv r).symm]
    have hcongr : (fun p : ι × (Fin r → ι) ↦ ∏ i : Fin (r + 1), F i ((finSuccFunEquiv r).symm p i))
        = fun p : ι × (Fin r → ι) ↦ F 0 p.1 * ∏ i : Fin r, F i.succ (p.2 i) := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    rw [hcongr]
    exact isCoeffFinite_mul_prod (F := F 0) (G := fun g : Fin r → ι ↦ ∏ i : Fin r, F i.succ (g i))
      (hF 0) (ih fun i ↦ hF i.succ)

/-- Distributing a finite product over `Fin r` across `formalSum`s of locally-finite families. -/
theorem prod_fin_formalSum {ι k : Type*} [CommRing k] {r : ℕ}
    {F : Fin r → ι → MvPowerSeries ℕ+ k} (hF : ∀ i : Fin r, IsCoeffFinite (F i)) :
    (∏ i : Fin r, formalSum (F i)) = formalSum (fun s : Fin r → ι ↦ ∏ i : Fin r, F i (s i)) := by
  induction r with
  | zero =>
    ext m
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_formalSum]
    exact (finsum_eq_single (fun _ : Fin 0 → ι ↦ MvPowerSeries.coeff m (1 : MvPowerSeries ℕ+ k))
      Fin.elim0 fun g hg ↦ (hg (funext fun x ↦ Fin.elim0 x)).elim).symm
  | succ r ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ hF i.succ),
      formalSum_mul_formalSum (F := F 0) (G := fun g : Fin r → ι ↦ ∏ i : Fin r, F i.succ (g i))
        (hF 0) (prod_fin_formalSum_isCoeffFinite fun i ↦ hF i.succ),
      ← formalSum_equiv (finSuccFunEquiv r)]
    refine formalSum_congr fun s ↦ ?_
    rw [Fin.prod_univ_succ, finSuccFunEquiv_apply]

end FormalSum

/-! ### 3. Bounded-degree and symmetric power series; the subalgebra $\Lambda$ -/

/-- A formal power series $P \in \mathbf{k}[[x_1, x_2, \ldots]]$ has bounded degree if there is
some $N \in \mathbb{N}$ above which all monomials have coefficient $0$. -/
def IsBoundedDegree {k : Type*} [Semiring k] (P : MvPowerSeries ℕ+ k) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ+ →₀ ℕ, N < m.degree → MvPowerSeries.coeff m P = 0

theorem isBoundedDegree_def {k : Type*} [Semiring k] (P : MvPowerSeries ℕ+ k) :
    IsBoundedDegree P ↔ ∃ N : ℕ, ∀ m : ℕ+ →₀ ℕ, N < m.degree → MvPowerSeries.coeff m P = 0 := by
  rfl

@[simp, grind =] theorem isBoundedDegree_iff {k : Type*} [Semiring k] {P : MvPowerSeries ℕ+ k} :
    IsBoundedDegree P ↔ ∃ N : ℕ, ∀ m : ℕ+ →₀ ℕ, N < m.degree → MvPowerSeries.coeff m P = 0 := by
  rfl

/-- A formal power series $P \in \mathbf{k}[[x_1, x_2, \ldots]]$ is symmetric if it is invariant
under every permutation of $\mathbb{N}_+$. -/
def IsSymmetricSeries {k : Type*} [CommSemiring k] (P : MvPowerSeries ℕ+ k) : Prop :=
  ∀ σ : Equiv.Perm ℕ+, MvPowerSeries.rename σ P = P

theorem isSymmetricSeries_def {k : Type*} [CommSemiring k] (P : MvPowerSeries ℕ+ k) :
    IsSymmetricSeries P ↔ ∀ σ : Equiv.Perm ℕ+, MvPowerSeries.rename σ P = P := by rfl

@[simp, grind =] theorem isSymmetricSeries_iff {k : Type*} [CommSemiring k]
    {P : MvPowerSeries ℕ+ k} :
    IsSymmetricSeries P ↔ ∀ σ : Equiv.Perm ℕ+, MvPowerSeries.rename σ P = P := by rfl

/-- Zero has bounded degree. -/
theorem IsBoundedDegree.zero {k : Type*} [Semiring k] :
    IsBoundedDegree (0 : MvPowerSeries ℕ+ k) := ⟨0, fun _ _ ↦ rfl⟩

/-- Every constant power series `MvPowerSeries.C r` has bounded degree. -/
theorem IsBoundedDegree.C {k : Type*} [Semiring k] (r : k) :
    IsBoundedDegree (MvPowerSeries.C r : MvPowerSeries ℕ+ k) :=
  ⟨0, fun m hm ↦ MvPowerSeries.coeff_C_of_ne_zero (fun h ↦ by simp [h] at hm) r⟩

/-- The unit power series `1` has bounded degree. -/
theorem IsBoundedDegree.one {k : Type*} [Semiring k] :
    IsBoundedDegree (1 : MvPowerSeries ℕ+ k) := IsBoundedDegree.C 1

/-- Bounded-degree formal power series are closed under addition. -/
theorem IsBoundedDegree.add {k : Type*} [Semiring k] {P Q : MvPowerSeries ℕ+ k}
    (hP : IsBoundedDegree P) (hQ : IsBoundedDegree Q) : IsBoundedDegree (P + Q) := by
  rcases hP with ⟨N₁, hN₁⟩; rcases hQ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  rw [map_add, hN₁ m ((le_max_left _ _).trans_lt hm), hN₂ m ((le_max_right _ _).trans_lt hm),
    add_zero]

/-- Bounded-degree formal power series are closed under negation. -/
theorem IsBoundedDegree.neg {k : Type*} [Ring k] {P : MvPowerSeries ℕ+ k}
    (hP : IsBoundedDegree P) : IsBoundedDegree (-P) := by
  rcases hP with ⟨N, hN⟩; exact ⟨N, fun m hm ↦ by rw [map_neg, hN m hm, neg_zero]⟩

/-- Bounded-degree formal power series are closed under multiplication. -/
theorem IsBoundedDegree.mul {k : Type*} [Semiring k] {P Q : MvPowerSeries ℕ+ k}
    (hP : IsBoundedDegree P) (hQ : IsBoundedDegree Q) : IsBoundedDegree (P * Q) := by
  classical
  rcases hP with ⟨N₁, hN₁⟩; rcases hQ with ⟨N₂, hN₂⟩
  refine ⟨N₁ + N₂, fun m hm ↦ ?_⟩
  rw [MvPowerSeries.coeff_mul]; apply Finset.sum_eq_zero
  rintro ⟨m₁, m₂⟩ hmem
  have hdeg : m₁.degree + m₂.degree = m.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hmem]
  by_cases h₁ : N₁ < m₁.degree
  · rw [hN₁ m₁ h₁, zero_mul]
  · rw [hN₂ m₂ (by omega), mul_zero]

/-- Zero is a symmetric formal power series. -/
theorem IsSymmetricSeries.zero {k : Type*} [CommSemiring k] :
    IsSymmetricSeries (0 : MvPowerSeries ℕ+ k) := fun _ ↦ map_zero _

/-- Every constant formal power series `MvPowerSeries.C r` is symmetric. -/
theorem IsSymmetricSeries.C {k : Type*} [CommSemiring k] (r : k) :
    IsSymmetricSeries (MvPowerSeries.C r : MvPowerSeries ℕ+ k) :=
  fun σ ↦ MvPowerSeries.rename_C σ r

/-- The unit formal power series `1` is symmetric. -/
theorem IsSymmetricSeries.one {k : Type*} [CommSemiring k] :
    IsSymmetricSeries (1 : MvPowerSeries ℕ+ k) := fun _ ↦ map_one _

/-- Symmetric formal power series are closed under addition. -/
theorem IsSymmetricSeries.add {k : Type*} [CommSemiring k] {P Q : MvPowerSeries ℕ+ k}
    (hP : IsSymmetricSeries P) (hQ : IsSymmetricSeries Q) :
    IsSymmetricSeries (P + Q) := fun σ ↦ by rw [map_add, hP σ, hQ σ]

/-- Symmetric formal power series are closed under negation. -/
theorem IsSymmetricSeries.neg {k : Type*} [CommRing k] {P : MvPowerSeries ℕ+ k}
    (hP : IsSymmetricSeries P) :
    IsSymmetricSeries (-P) := fun σ ↦ by rw [map_neg, hP σ]

/-- Symmetric formal power series are closed under multiplication. -/
theorem IsSymmetricSeries.mul {k : Type*} [CommSemiring k] {P Q : MvPowerSeries ℕ+ k}
    (hP : IsSymmetricSeries P) (hQ : IsSymmetricSeries Q) :
    IsSymmetricSeries (P * Q) := fun σ ↦ by rw [map_mul, hP σ, hQ σ]

/-- The $\mathbf{k}$-algebra $\Lambda$ of symmetric bounded-degree formal power series in
$\mathbf{k}[[x_1, x_2, x_3, \ldots]]$. -/
def symmetricFunctions (k : Type*) [CommRing k] : Subalgebra k (MvPowerSeries ℕ+ k) where
  carrier := { P | IsSymmetricSeries P ∧ IsBoundedDegree P }
  mul_mem' hP hQ := ⟨hP.1.mul hQ.1, hP.2.mul hQ.2⟩
  one_mem' := ⟨IsSymmetricSeries.one, IsBoundedDegree.one⟩
  add_mem' hP hQ := ⟨hP.1.add hQ.1, hP.2.add hQ.2⟩
  zero_mem' := ⟨IsSymmetricSeries.zero, IsBoundedDegree.zero⟩
  algebraMap_mem' _ := by
    rw [MvPowerSeries.algebraMap_apply]; exact ⟨IsSymmetricSeries.C _, IsBoundedDegree.C _⟩

theorem symmetricFunctions_def (k : Type*) [CommRing k] :
    (symmetricFunctions k : Set (MvPowerSeries ℕ+ k)) =
      { P | IsSymmetricSeries P ∧ IsBoundedDegree P } := by rfl

@[simp, grind =] theorem mem_symmetricFunctions_iff {k : Type*} [CommRing k]
    {P : MvPowerSeries ℕ+ k} :
    P ∈ symmetricFunctions k ↔ IsSymmetricSeries P ∧ IsBoundedDegree P := by rfl

/-! ### 4. Power-sum symmetric functions $p_n$ and $p_\lambda$ -/

/-- For positive $n$, the family $j \mapsto x_j^n$ in `MvPowerSeries ℕ+ k` is coefficientwise
finitely supported. -/
theorem isCoeffFinite_X_pow {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) :
    IsCoeffFinite (fun j : ℕ+ ↦ (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ n) := by
  rw [isCoeffFinite_iff]; intro m
  by_cases hm : ∃ j₀ : ℕ+, m = Finsupp.single j₀ n
  · obtain ⟨j₀, rfl⟩ := hm
    refine (Set.finite_singleton j₀).subset fun j hj ↦ ?_
    simp only [Function.mem_support, MvPowerSeries.coeff_X_pow, ne_eq] at hj
    split_ifs at hj with hsingle
    · rw [Finsupp.single_eq_single_iff] at hsingle
      rcases hsingle with ⟨rfl, -⟩ | ⟨hn0, -⟩
      · exact Set.mem_singleton _
      · omega
    · exact (hj rfl).elim
  · refine Set.finite_empty.subset fun j hj ↦ ?_
    simp only [Function.mem_support, MvPowerSeries.coeff_X_pow, ne_eq] at hj
    split_ifs at hj with hsingle
    · exact hm ⟨j, hsingle⟩
    · exact hj rfl

/-- The $n$-th power-sum symmetric function $p_n \in \mathbf{k}[[x_1, x_2, \ldots]]$, defined by
$p_0 = 1$ and $p_n = \sum_{j \ge 1} x_j^n$ for $n \ge 1$. -/
noncomputable def powerSum (k : Type*) [CommRing k] (n : ℕ) : MvPowerSeries ℕ+ k :=
  if n = 0 then 1 else formalSum (fun j : ℕ+ ↦ (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ n)

theorem powerSum_def (k : Type*) [CommRing k] (n : ℕ) :
    powerSum k n =
      if n = 0 then 1 else formalSum (fun j : ℕ+ ↦ (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ n) :=
  by rfl

@[simp, grind =] theorem powerSum_zero (k : Type*) [CommRing k] : powerSum k 0 = 1 := by rfl

/-- For $n > 0$, $p_n = \sum_{j \ge 1} x_j^n$. -/
theorem powerSum_of_pos {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) :
    powerSum k n = formalSum (fun j : ℕ+ ↦ (MvPowerSeries.X j : MvPowerSeries ℕ+ k) ^ n) := by
  rw [powerSum_def, ite_eq_right hn.ne']

/-- Explicit monomial coefficient formula for $p_n$ when $n > 0$: the coefficient of $m$ in $p_n$
is $1$ if $m = x_j^n$ for some $j \in \mathbb{N}_+$, and $0$ otherwise. -/
theorem coeff_powerSum_of_pos {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) (m : ℕ+ →₀ ℕ)
    [Decidable (∃ j : ℕ+, m = Finsupp.single j n)] :
    MvPowerSeries.coeff m (powerSum k n) = if ∃ j : ℕ+, m = Finsupp.single j n then 1 else 0 := by
  rw [powerSum_of_pos hn, coeff_formalSum]
  split_ifs with hm
  · obtain ⟨j₀, rfl⟩ := hm
    rw [finsum_eq_single _ j₀]
    · simp [MvPowerSeries.coeff_X_pow]
    · intro j hj
      rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
      intro hsingle
      rw [Finsupp.single_eq_single_iff] at hsingle
      rcases hsingle with ⟨rfl, -⟩ | ⟨hn0, -⟩
      · exact hj rfl
      · omega
  · refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    rw [MvPowerSeries.coeff_X_pow, ite_eq_right]; exact fun h ↦ hm ⟨j, h⟩

private theorem coeff_rename_perm {k : Type*} [CommSemiring k] (σ : Equiv.Perm ℕ+)
    (P : MvPowerSeries ℕ+ k) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.rename σ P) =
      MvPowerSeries.coeff (m.mapDomain σ.symm) P := by
  have hm : m = Finsupp.embDomain σ.toEmbedding (m.mapDomain σ.symm) := by
    rw [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding, ← Finsupp.mapDomain_comp,
      σ.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [hm]
  change MvPowerSeries.coeff (Finsupp.embDomain σ.toEmbedding (m.mapDomain σ.symm))
    (MvPowerSeries.rename σ.toEmbedding P) = _
  exact MvPowerSeries.coeff_embDomain_rename σ.toEmbedding P (m.mapDomain σ.symm)

/-- Every power-sum series $p_n$ belongs to the symmetric function algebra $\Lambda$. -/
theorem powerSum_mem_symmetricFunctions (k : Type*) [CommRing k] (n : ℕ) :
    powerSum k n ∈ symmetricFunctions k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [powerSum_zero]; exact (symmetricFunctions k).one_mem
  · classical
    rw [mem_symmetricFunctions_iff]
    refine ⟨isSymmetricSeries_iff.mpr fun σ ↦ ?_, isBoundedDegree_iff.mpr ⟨n, fun m hm ↦ ?_⟩⟩
    · ext m
      rw [coeff_rename_perm, coeff_powerSum_of_pos hn, coeff_powerSum_of_pos hn]
      congr 1
      exact propext ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, by
          have := congrArg (Finsupp.mapDomain σ) hj
          rwa [← Finsupp.mapDomain_comp, σ.self_comp_symm, Finsupp.mapDomain_id,
            Finsupp.mapDomain_single] at this⟩,
        fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simp [hj]⟩⟩
    · rw [coeff_powerSum_of_pos hn, ite_eq_right]
      rintro ⟨j, rfl⟩; simp only [Finsupp.degree_single] at hm; exact lt_irrefl n hm

/-- Ring-homomorphism functoriality of `powerSum`. -/
@[simp]
theorem map_powerSum {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k') (n : ℕ) :
    MvPowerSeries.map φ (powerSum k n) = powerSum k' n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · classical
    ext m; rw [MvPowerSeries.coeff_map, coeff_powerSum_of_pos hn, coeff_powerSum_of_pos hn]
    split_ifs <;> simp

/-- Partition power-sum symmetric function $p_\lambda = \prod_{i \ge 1} p_{\lambda_i}$ for a
sequence partition $\lambda$. -/
noncomputable def powerSumSeq (k : Type*) [CommRing k] (μ : SeqPartition) :
    MvPowerSeries ℕ+ k := ∏ᶠ i : ℕ+, powerSum k (μ i)

theorem powerSumSeq_def (k : Type*) [CommRing k] (μ : SeqPartition) :
    powerSumSeq k μ = ∏ᶠ i : ℕ+, powerSum k (μ i) := by rfl

private def pnatSuccEmb : ℕ ↪ ℕ+ where
  toFun := Nat.succPNat
  inj' _ _ h := Nat.succ.inj (congrArg PNat.val h)

/-- All but finitely many factors in $\prod_{i \ge 1} p_{\mu_i}$ equal $1$. -/
theorem finite_mulSupport_powerSum_seqPartition (k : Type*) [CommRing k] (μ : SeqPartition) :
    (Function.mulSupport fun i : ℕ+ ↦ powerSum k (μ i)).Finite := by
  obtain ⟨N, hN⟩ := μ.eventually_zero
  refine ((Finset.range N.1).map pnatSuccEmb).finite_toSet.subset fun i hi ↦ ?_
  rw [Function.mem_mulSupport] at hi
  by_contra hiS
  have hle : N ≤ i := by
    by_contra hlt
    have hi_lt : (i : ℕ) < (N : ℕ) := not_le.mp (mt (PNat.coe_le_coe N i).mp hlt)
    apply hiS
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨i.1 - 1, Finset.mem_range.mpr ((Nat.sub_le (i : ℕ) 1).trans_lt hi_lt),
      PNat.succPNat_natPred i⟩
  exact hi (by rw [hN i hle, powerSum_zero])

section PowerSumSeqTopology

open scoped MvPowerSeries.WithPiTopology

/-- In `MvPowerSeries.WithPiTopology`, the infinite product $\prod_{i \ge 1} p_{\mu_i}$ converges
unconditionally to `powerSumSeq k μ`. -/
theorem hasProd_powerSum_seqPartition (k : Type*) [CommRing k] [TopologicalSpace k]
    (μ : SeqPartition) : HasProd (fun i : ℕ+ ↦ powerSum k (μ i)) (powerSumSeq k μ) := by
  have hfin := finite_mulSupport_powerSum_seqPartition k μ
  rw [powerSumSeq_def, finprod_eq_prod _ hfin]
  refine hasProd_prod_of_ne_finset_one fun i hi ↦ ?_
  rwa [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hi

/-- Over a discrete base ring `k`, the topological infinite product $\prod'_{i \ge 1} p_{\mu_i}$
equals `powerSumSeq k μ`. -/
theorem tprod_powerSum_eq_powerSumSeq (k : Type*) [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k] (μ : SeqPartition) :
    (∏' i : ℕ+, powerSum k (μ i)) = powerSumSeq k μ :=
  (hasProd_powerSum_seqPartition k μ).tprod_eq

end PowerSumSeqTopology

@[simp, grind =] theorem powerSumSeq_empty (k : Type*) [CommRing k] :
    powerSumSeq k SeqPartition.empty = 1 := by simp [powerSumSeq_def]

/-- Finite-list expression for `powerSumSeq`: for any weakly decreasing list
$l = (\lambda_1, \ldots, \lambda_r)$, $p_l = p_{\lambda_1} p_{\lambda_2} \cdots p_{\lambda_r}$. -/
@[simp]
theorem powerSumSeq_ofDescList (k : Type*) [CommRing k] (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    powerSumSeq k (SeqPartition.ofDescList l hl) = (l.map (powerSum k)).prod := by
  let S : Finset ℕ+ := (Finset.range l.length).map pnatSuccEmb
  have hsupp : Function.mulSupport (fun i : ℕ+ ↦ powerSum k (SeqPartition.ofDescList l hl i)) ⊆
      (S : Set ℕ+) := fun i hi ↦ by
    rw [Function.mem_mulSupport, SeqPartition.ofDescList_apply] at hi
    by_cases hlt : i.1 - 1 < l.length
    · exact Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨i.1 - 1, Finset.mem_range.mpr hlt, PNat.succPNat_natPred i⟩)
    · exact (hi (by rw [List.getD_eq_default l 0 (not_lt.mp hlt), powerSum_zero])).elim
  rw [powerSumSeq_def, finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_map]
  have hprod : (∏ x ∈ Finset.range l.length,
      powerSum k (SeqPartition.ofDescList l hl (pnatSuccEmb x))) =
        ∏ x ∈ Finset.range l.length, powerSum k (l.getD x 0) :=
    Finset.prod_congr rfl fun x _ ↦ by rw [SeqPartition.ofDescList_apply]; rfl
  rw [hprod]; clear S hsupp hprod hl
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    have hleft : (∏ x ∈ Finset.range l.length, powerSum k ((l ++ [a]).getD x 0)) =
        ∏ x ∈ Finset.range l.length, powerSum k (l.getD x 0) :=
      Finset.prod_congr rfl fun x hx ↦ by rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hx)]
    have hlast : (l ++ [a]).getD l.length 0 = a := by
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    rw [hleft, ih, hlast]

/-- Every partition power-sum series $p_\mu$ belongs to the symmetric function algebra $\Lambda$. -/
theorem powerSumSeq_mem_symmetricFunctions (k : Type*) [CommRing k] (μ : SeqPartition) :
    powerSumSeq k μ ∈ symmetricFunctions k := by
  rw [powerSumSeq_def]
  exact finprod_induction (· ∈ symmetricFunctions k) (symmetricFunctions k).one_mem
    (fun _ _ ↦ (symmetricFunctions k).mul_mem) fun i ↦ powerSum_mem_symmetricFunctions k (μ i)

/-- Ring-homomorphism functoriality of `powerSumSeq`. -/
@[simp]
theorem map_powerSumSeq {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k')
    (μ : SeqPartition) :
    MvPowerSeries.map φ (powerSumSeq k μ) = powerSumSeq k' μ := by
  rw [powerSumSeq_def, powerSumSeq_def,
    map_finprod (MvPowerSeries.map φ) (finite_mulSupport_powerSum_seqPartition k μ)]
  exact finprod_congr fun i ↦ map_powerSum φ (μ i)

@[simp] theorem coeff_powerSum_single {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) (j : ℕ+) :
    MvPowerSeries.coeff (Finsupp.single j n) (powerSum k n) = 1 := by
  classical
  rw [coeff_powerSum_of_pos hn, ite_eq_left ⟨j, rfl⟩]

/-- Non-degeneracy witness over $\mathbb{Z}$: $p_{(2,1)}$ and $p_{(3)}$ are distinct elements of
`symmetricFunctions ℤ` of homogeneous degree $3$ (differing at $x_1^2 x_2$). -/
theorem powerSumSeq_two_one_ne_three_int :
    let h21 : [2, 1].Pairwise (· ≥ ·) := by decide
    let h3 : [3].Pairwise (· ≥ ·) := by decide
    powerSumSeq ℤ (SeqPartition.ofDescList [2, 1] h21) ≠
      powerSumSeq ℤ (SeqPartition.ofDescList [3] h3) := by
  intro _ _ heq
  rw [powerSumSeq_ofDescList, powerSumSeq_ofDescList] at heq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
  let m : ℕ+ →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  have hc := congrArg (MvPowerSeries.coeff m) heq
  have hm1 : m 1 = 2 := by simp [m]
  have hm2 : m 2 = 1 := by simp [m]
  have h3_zero : MvPowerSeries.coeff m (powerSum ℤ 3) = 0 := by
    classical
    rw [coeff_powerSum_of_pos (by decide), ite_eq_right]; rintro ⟨j, hj⟩
    have h1 := congrArg (fun f : ℕ+ →₀ ℕ ↦ f 1) hj
    simp only [hm1, Finsupp.single_apply] at h1; split_ifs at h1; omega
  have h21_one : MvPowerSeries.coeff m (powerSum ℤ 2 * powerSum ℤ 1) = 1 := by
    classical
    rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single 1 2, Finsupp.single 2 1)]
    · rw [coeff_powerSum_single (by decide), coeff_powerSum_single (by decide), mul_one]
    · rintro ⟨d₁, d₂⟩ hmem hne
      by_cases h1 : MvPowerSeries.coeff d₁ (powerSum ℤ 2) = 0
      · simp [h1]
      · by_cases h2 : MvPowerSeries.coeff d₂ (powerSum ℤ 1) = 0
        · simp [h2]
        · exfalso; apply hne
          rw [coeff_powerSum_of_pos (by decide)] at h1; rw [coeff_powerSum_of_pos (by decide)] at h2
          split_ifs at h1 h2 with hex1 hex2
          · obtain ⟨j₁, rfl⟩ := hex1; obtain ⟨j₂, rfl⟩ := hex2
            have hsum := Finset.mem_antidiagonal.mp hmem
            have hj1 : j₁ = 1 := by
              by_contra hne1
              have hval := congrArg (fun f : ℕ+ →₀ ℕ ↦ f 1) hsum
              simp only [Finsupp.add_apply, hm1, Finsupp.single_apply] at hval
              split_ifs at hval; omega
            subst hj1
            have hj2 : j₂ = 2 := by
              have hval := congrArg (fun f : ℕ+ →₀ ℕ ↦ f 2) hsum
              have h12 : (1 : ℕ+) ≠ 2 := by decide
              simp only [Finsupp.add_apply, hm2, Finsupp.single_eq_of_ne h12.symm, zero_add,
                Finsupp.single_apply] at hval
              split_ifs at hval with h2eq; exact h2eq
            subst hj2; rfl
          all_goals simp at h1 h2
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  rw [h21_one, h3_zero] at hc; exact one_ne_zero hc

end Papers.arxiv_1604_03063
