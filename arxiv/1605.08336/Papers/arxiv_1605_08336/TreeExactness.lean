module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.MinSum
public import Papers.arxiv_1605_08336.FixedPointExactness

/-!
# Finite-Time Exactness of Gaussian Belief Propagation on Trees

This module proves finite-time convergence of synchronous Gaussian belief propagation to the exact
weighted least-squares (WLS) solution on any tree linear-Gaussian factor graph (Section II,
`smartgrid.tex:161`), using `PaperLib.Probability.GraphicalModel.MinSum` subtree decompositions:

1. `tree_infoBp_isFixedPoint`, `tree_infoBp_exact_wls`, `tree_infoBp_isMinOn_wls`:
   on **any** tree factor graph (`htree : FG.bipartiteGraph.IsTree`) with nonzero edge Jacobian
   entries (`hJ`) and full-column-rank Jacobian (`hJ_inj : Function.Injective FG.J.mulVec`) —
   allowing degree-1 variable nodes (initialized/uninformative `ξ → ∞` messages) and arbitrary
   initializations `init : InfoBPMessages V F` — canonical Gaussian BP stabilizes within
   `Fintype.card V + Fintype.card F` iterations to a valid fixed point with strictly positive
   marginal precisions solving the weighted normal equations and minimizing `wlsObjective`.
2. `tree_bp_isFixedPoint`, `tree_bp_exact_wls`, `tree_bp_isMinOn_wls`:
   corollaries in variance form `(r, v)` when no variable node has degree 1.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix ProbabilityTheory

/-! ### 1. Directed Subtree Cardinality on Acyclic Factor Graphs -/

/-- Number of vertices in `ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v`, the directed
subtree rooted at `v` away from `u`. -/
def subtreeCard {V F : Type*} [Fintype V] [Fintype F]
    (FG : LinearGaussianFactorGraph V F) (u v : V ⊕ F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : V ⊕ F ↦
    w ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v)).card

theorem subtreeCard_pos {V F : Type*} [Fintype V] [Fintype F]
    (FG : LinearGaussianFactorGraph V F) (u v : V ⊕ F) :
    1 ≤ subtreeCard FG u v := by
  classical
  unfold subtreeCard
  refine Finset.one_le_card.mpr ⟨v, ?_⟩
  simp

theorem subtreeCard_le_card {V F : Type*} [Fintype V] [Fintype F]
    (FG : LinearGaussianFactorGraph V F) (u v : V ⊕ F) :
    subtreeCard FG u v ≤ Fintype.card V + Fintype.card F := by
  classical
  unfold subtreeCard
  calc
    (Finset.univ.filter (fun w : V ⊕ F ↦
        w ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v)).card
      ≤ (Finset.univ : Finset (V ⊕ F)).card := Finset.card_filter_le _ _
    _ = Fintype.card (V ⊕ F) := Finset.card_univ
    _ = Fintype.card V + Fintype.card F := Fintype.card_sum

theorem subtreeCard_lt_of_adj {V F : Type*} [Fintype V] [Fintype F]
    (FG : LinearGaussianFactorGraph V F) (hacyc : FG.bipartiteGraph.IsAcyclic)
    {u v w : V ⊕ F} (hadj : FG.bipartiteGraph.Adj u v)
    (hw : FG.bipartiteGraph.Adj v w) (hwu : w ≠ u) :
    subtreeCard FG v w < subtreeCard FG u v := by
  classical
  unfold subtreeCard
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [ProbabilityTheory.subtreeVerts_eq_insert_biUnion hacyc hadj]
    refine Set.mem_insert_of_mem v ?_
    rw [Set.mem_iUnion₂]
    exact ⟨w, ⟨hw, hwu⟩, hz⟩
  · have hv_mem : v ∈ Finset.univ.filter (fun z : V ⊕ F ↦
        z ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v) := by simp
    rw [← heq] at hv_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    exact ProbabilityTheory.notMem_subtreeVerts_left hacyc hw hv_mem

/-! ### 2. Canonical Information-Form Subtree Messages and General Tree Exactness -/

/-- Canonical directed subtree message in canonical information form along edge `v → u` in a
factor graph, defined by well-founded recursion on `subtreeCard FG u v`. -/
def canonicalInfoSubtreeMsg {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj] :
    V ⊕ F → V ⊕ F → InfoGaussianMsg
  | .inr s, .inl m =>
    { prec := ∑ a ∈ (FG.varNeighbors m).erase s,
        if _h : subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) then
          (canonicalInfoSubtreeMsg FG (.inl m) (.inr a)).prec
        else 0
      info := ∑ a ∈ (FG.varNeighbors m).erase s,
        if _h : subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) then
          (canonicalInfoSubtreeMsg FG (.inl m) (.inr a)).info
        else 0 }
  | .inl m, .inr s =>
    let v2f : V → F → InfoGaussianMsg := fun b _ ↦
      if _h : subtreeCard FG (.inr s) (.inl b) < subtreeCard FG (.inl m) (.inr s) then
        canonicalInfoSubtreeMsg FG (.inr s) (.inl b)
      else InfoGaussianMsg.uninformative
    infoFactorToVarUpdate FG v2f s m
  | .inl _, .inl _ => InfoGaussianMsg.uninformative
  | .inr _, .inr _ => InfoGaussianMsg.uninformative
termination_by u v => subtreeCard FG u v
decreasing_by
  all_goals assumption

theorem canonicalInfoSubtreeMsg_inr_inl {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic) {m : V} {s : F} (hadj : FG.adj m s) :
    canonicalInfoSubtreeMsg FG (.inr s) (.inl m) =
      infoVarToFactorUpdate FG (fun a n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr a)) m s := by
  have hlt : ∀ a ∈ (FG.varNeighbors m).erase s,
      subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) := by
    intro a ha
    have hma : FG.adj m a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
    have hne : a ≠ s := Finset.ne_of_mem_erase ha
    exact subtreeCard_lt_of_adj FG hacyc ((FG.bipartiteGraph_adj_inr_inl s m).mpr hadj)
      ((FG.bipartiteGraph_adj_inl_inr m a).mpr hma) (fun h ↦ hne (Sum.inr.inj h))
  rw [canonicalInfoSubtreeMsg]
  ext <;> simp only [infoVarToFactorUpdate_prec, infoVarToFactorUpdate_info]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hlt a ha))]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hlt a ha))]

theorem canonicalInfoSubtreeMsg_inl_inr {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic) {m : V} {s : F} (hadj : FG.adj m s) :
    canonicalInfoSubtreeMsg FG (.inl m) (.inr s) =
      infoFactorToVarUpdate FG (fun b a ↦ canonicalInfoSubtreeMsg FG (.inr a) (.inl b)) s m := by
  have hlt : ∀ b ∈ (FG.factorNeighbors s).erase m,
      subtreeCard FG (.inr s) (.inl b) < subtreeCard FG (.inl m) (.inr s) := by
    intro b hb
    have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
    have hne : b ≠ m := Finset.ne_of_mem_erase hb
    exact subtreeCard_lt_of_adj FG hacyc ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
      ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs) (fun h ↦ hne (Sum.inl.inj h))
  rw [canonicalInfoSubtreeMsg]
  refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
  exact dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hlt b hb))

private theorem canonicalInfoSubtreeMsg_isValid_aux {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (n : ℕ) :
    ∀ u v : V ⊕ F, subtreeCard FG u v ≤ n →
      (canonicalInfoSubtreeMsg FG u v).IsValid := by
  induction n with
  | zero =>
    intro u v hle
    exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG u v))
  | succ n ih =>
    intro u v hle
    rcases u with m | s <;> rcases v with m' | s'
    · rw [canonicalInfoSubtreeMsg]; exact InfoGaussianMsg.isValid_uninformative
    · rw [canonicalInfoSubtreeMsg]; exact infoFactorToVarUpdate_isValid FG _ _ _
    · rw [canonicalInfoSubtreeMsg]
      have hterm : ∀ a ∈ (FG.varNeighbors m').erase s,
          (if _h : subtreeCard FG (.inl m') (.inr a) < subtreeCard FG (.inr s) (.inl m') then
            (canonicalInfoSubtreeMsg FG (.inl m') (.inr a)).prec else 0) ≥ 0 := by
        intro a _
        split_ifs with hlt
        · exact InfoGaussianMsg.IsValid.nonneg (ih (.inl m') (.inr a) (by omega))
        · exact le_rfl
      rw [InfoGaussianMsg.isValid_def]
      refine ⟨Finset.sum_nonneg hterm, fun hzero ↦ ?_⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg hterm] at hzero
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hz := hzero a ha
      split_ifs with hlt
      · simp only [hlt, ↓reduceDIte] at hz
        exact InfoGaussianMsg.IsValid.info_eq_zero (ih (.inl m') (.inr a) (by omega)) hz
      · rfl
    · rw [canonicalInfoSubtreeMsg]; exact InfoGaussianMsg.isValid_uninformative

theorem canonicalInfoSubtreeMsg_isValid {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (u v : V ⊕ F) :
    (canonicalInfoSubtreeMsg FG u v).IsValid :=
  canonicalInfoSubtreeMsg_isValid_aux FG (subtreeCard FG u v) u v le_rfl

private theorem infoBpIterate_eq_canonicalInfoSubtreeMsg {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (init : InfoBPMessages V F) (n : ℕ) :
    ∀ k ≥ n,
      (∀ m s, FG.adj m s → subtreeCard FG (.inr s) (.inl m) ≤ n →
        (infoBpIterate FG init k).varToFactor m s =
          canonicalInfoSubtreeMsg FG (.inr s) (.inl m)) ∧
      (∀ s m, FG.adj m s → subtreeCard FG (.inl m) (.inr s) ≤ n →
        (infoBpIterate FG init k).factorToVar s m =
          canonicalInfoSubtreeMsg FG (.inl m) (.inr s)) := by
  induction n with
  | zero =>
    intro k _
    refine ⟨fun m s _ hle ↦ ?_, fun s m _ hle ↦ ?_⟩
    · exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inr s) (.inl m)))
    · exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inl m) (.inr s)))
  | succ n ih =>
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨ih_v2f, ih_f2v⟩ := ih k' (Nat.succ_le_succ_iff.mp hk)
    refine ⟨fun m s hadj hle ↦ ?_, fun s m hadj hle ↦ ?_⟩
    · rw [infoBpIterate_succ, infoBpStep_varToFactor,
        canonicalInfoSubtreeMsg_inr_inl FG hacyc hadj]
      refine infoVarToFactorUpdate_congr FG fun a ha ↦ ?_
      have hma : FG.adj m a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
      have hne : a ≠ s := Finset.ne_of_mem_erase ha
      have hlt := subtreeCard_lt_of_adj FG hacyc
        ((FG.bipartiteGraph_adj_inr_inl s m).mpr hadj)
        ((FG.bipartiteGraph_adj_inl_inr m a).mpr hma) (fun h ↦ hne (Sum.inr.inj h))
      exact ih_f2v a m hma (by omega)
    · rw [infoBpIterate_succ, infoBpStep_factorToVar,
        canonicalInfoSubtreeMsg_inl_inr FG hacyc hadj]
      refine infoFactorToVarUpdate_congr FG fun b hb ↦ ?_
      have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
      have hne : b ≠ m := Finset.ne_of_mem_erase hb
      have hlt := subtreeCard_lt_of_adj FG hacyc
        ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
        ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs) (fun h ↦ hne (Sum.inl.inj h))
      exact ih_v2f b s hbs (by omega)

/-- **Finite-Time Fixed-Point Theorem on Trees (Canonical Form)**: on any tree linear-Gaussian
factor graph, after `k ≥ Fintype.card V + Fintype.card F` synchronous canonical BP iterations
from an arbitrary initialization `init`, all edge messages match `canonicalInfoSubtreeMsg`, form
a valid fixed point of the canonical BP equations, and share the canonical marginals. -/
theorem tree_infoBp_isFixedPoint {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (init : InfoBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    (infoBpIterate FG init k).IsValid FG ∧
      (∀ m a, FG.adj m a →
        (infoBpIterate FG init k).varToFactor m a =
          infoVarToFactorUpdate FG (infoBpIterate FG init k).factorToVar m a) ∧
      (∀ a m, FG.adj m a →
        (infoBpIterate FG init k).factorToVar a m =
          infoFactorToVarUpdate FG (infoBpIterate FG init k).varToFactor a m) ∧
      (∀ m : V, infoMarginal FG (infoBpIterate FG init k).factorToVar m =
        infoMarginal FG (fun a n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr a)) m) := by
  set N := Fintype.card V + Fintype.card F
  have hacyc : FG.bipartiteGraph.IsAcyclic := SimpleGraph.IsTree.isAcyclic htree
  obtain ⟨hk_v2f, hk_f2v⟩ :=
    infoBpIterate_eq_canonicalInfoSubtreeMsg FG hacyc init N k hk
  refine ⟨?_, fun m a hadj ↦ ?_, fun a m hadj ↦ ?_, fun m ↦ ?_⟩
  · rw [InfoBPMessages.isValid_def]
    intro m a hadj
    rw [hk_v2f m a hadj (subtreeCard_le_card FG _ _),
      hk_f2v a m hadj (subtreeCard_le_card FG _ _)]
    exact ⟨canonicalInfoSubtreeMsg_isValid FG _ _, canonicalInfoSubtreeMsg_isValid FG _ _⟩
  · have h1 := hk_v2f m a hadj (subtreeCard_le_card FG _ _)
    have hcongr : infoVarToFactorUpdate FG (infoBpIterate FG init k).factorToVar m a =
        infoVarToFactorUpdate FG (fun c n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr c)) m a :=
      infoVarToFactorUpdate_congr FG fun c hc ↦
        hk_f2v c m ((FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase hc))
          (subtreeCard_le_card FG _ _)
    rw [h1, hcongr, ← canonicalInfoSubtreeMsg_inr_inl FG hacyc hadj]
  · have h1 := hk_f2v a m hadj (subtreeCard_le_card FG _ _)
    have hcongr : infoFactorToVarUpdate FG (infoBpIterate FG init k).varToFactor a m =
        infoFactorToVarUpdate FG (fun b c ↦ canonicalInfoSubtreeMsg FG (.inr c) (.inl b)) a m :=
      infoFactorToVarUpdate_congr FG fun b hb ↦
        hk_v2f b a ((FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb))
          (subtreeCard_le_card FG _ _)
    rw [h1, hcongr, ← canonicalInfoSubtreeMsg_inl_inr FG hacyc hadj]
  · ext <;> simp only [infoMarginal_prec, infoMarginal_info]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hk_f2v a m ((FG.mem_varNeighbors).mp ha) (subtreeCard_le_card FG _ _)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hk_f2v a m ((FG.mem_varNeighbors).mp ha) (subtreeCard_le_card FG _ _)]

/-! ### 3. Marginal Precision Positivity on Observable Trees -/

private theorem exists_zero_prec_child_var {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {m : V} {s : F} (hadj : FG.adj m s)
    (hz : (canonicalInfoSubtreeMsg FG (.inl m) (.inr s)).prec = 0) :
    ∃ b ∈ (FG.factorNeighbors s).erase m,
      (canonicalInfoSubtreeMsg FG (.inr s) (.inl b)).prec = 0 := by
  rw [canonicalInfoSubtreeMsg_inl_inr FG hacyc hadj] at hz
  by_contra hnone
  push Not at hnone
  have hpos : 0 < (infoFactorToVarUpdate FG
      (fun b a ↦ canonicalInfoSubtreeMsg FG (.inr a) (.inl b)) s m).prec := by
    rw [infoFactorToVarUpdate_prec_pos_iff]
    refine ⟨hJ m s hadj, fun b hb _ ↦ ?_⟩
    have hv := canonicalInfoSubtreeMsg_isValid FG (.inr s) (.inl b)
    exact lt_of_le_of_ne (InfoGaussianMsg.IsValid.nonneg hv) (Ne.symm (hnone b hb))
  linarith

private theorem notMem_subtree_of_adj_of_notMem {V F : Type*}
    (FG : LinearGaussianFactorGraph V F)
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    {u v : V ⊕ F} (hadj : FG.bipartiteGraph.Adj u v)
    {w z : V ⊕ F} (hwz : FG.bipartiteGraph.Adj w z) (hzu : z ≠ u)
    (hz_not : z ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v) :
    w ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph u v :=
  fun hw ↦ hz_not (ProbabilityTheory.mem_subtreeVerts_of_adj hacyc hadj hw hwz hzu)

private theorem mem_subtree_inl_inr_of_mem_inr_inl {V F : Type*}
    (FG : LinearGaussianFactorGraph V F)
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    {m b : V} {s : F} (hm : FG.adj m s) (hb : FG.adj b s) (hbm : b ≠ m)
    {z : V ⊕ F} (hz : z ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl b)) :
    z ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m) (.inr s) := by
  rw [ProbabilityTheory.subtreeVerts_eq_insert_biUnion hacyc
    ((FG.bipartiteGraph_adj_inl_inr m s).mpr hm)]
  refine Set.mem_insert_of_mem _ ?_
  rw [Set.mem_iUnion₂]
  exact ⟨.inl b, ⟨(FG.bipartiteGraph_adj_inr_inl s b).mpr hb, fun h ↦ hbm (Sum.inl.inj h)⟩, hz⟩

private theorem mem_subtree_inr_inl_of_mem_inl_inr {V F : Type*}
    (FG : LinearGaussianFactorGraph V F)
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    {b : V} {s a : F} (hs : FG.adj b s) (ha : FG.adj b a) (has : a ≠ s)
    {z : V ⊕ F} (hz : z ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr a)) :
    z ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl b) := by
  rw [ProbabilityTheory.subtreeVerts_eq_insert_biUnion hacyc
    ((FG.bipartiteGraph_adj_inr_inl s b).mpr hs)]
  refine Set.mem_insert_of_mem _ ?_
  rw [Set.mem_iUnion₂]
  exact ⟨.inr a, ⟨(FG.bipartiteGraph_adj_inl_inr b a).mpr ha, fun h ↦ has (Sum.inr.inj h)⟩, hz⟩

private noncomputable def nullVecFromFactor {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (m : V) (s : F) (val : ℝ) : V → ℝ :=
  @dite (V → ℝ) (FG.adj m s ∧ (canonicalInfoSubtreeMsg FG (.inl m) (.inr s)).prec = 0)
    (Classical.propDecidable _)
    (fun h ↦
      let hex := exists_zero_prec_child_var FG hacyc hJ h.1 h.2
      let b := Classical.choose hex
      let vb : ℝ := -(FG.J s m / FG.J s b) * val
      let tail : V → ℝ := fun w ↦ ∑ a ∈ (FG.varNeighbors b).erase s,
        if _hlt : subtreeCard FG (.inl b) (.inr a) < subtreeCard FG (.inl m) (.inr s) then
          nullVecFromFactor FG hacyc hJ b a vb w
        else 0
      Function.update tail b vb)
    (fun _ ↦ 0)
termination_by subtreeCard FG (.inl m) (.inr s)
decreasing_by
  exact _hlt

private theorem nullVecFromFactor_support {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0) :
    ∀ n (m : V) (s : F) (val : ℝ) (w : V),
      subtreeCard FG (.inl m) (.inr s) ≤ n →
      Sum.inl w ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m) (.inr s) →
      nullVecFromFactor FG hacyc hJ m s val w = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m s _ _ hle _
    exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inl m) (.inr s)))
  | succ n ih =>
    intro m s val w hle hw
    rw [nullVecFromFactor]
    split_ifs with h
    · set hex := exists_zero_prec_child_var FG hacyc hJ h.1 h.2
      set b := Classical.choose hex
      have hb_mem : b ∈ (FG.factorNeighbors s).erase m := (Classical.choose_spec hex).1
      have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb_mem)
      have hbm : b ≠ m := Finset.ne_of_mem_erase hb_mem
      have hb_in : Sum.inl b ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m) (.inr s) :=
        mem_subtree_inl_inr_of_mem_inr_inl FG hacyc h.1 hbs hbm
          (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
      have hwb : w ≠ b := fun heq ↦ hw (heq ▸ hb_in)
      rw [Function.update_of_ne hwb]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      split_ifs with hlt
      · change subtreeCard FG (.inl b) (.inr a) < subtreeCard FG (.inl m) (.inr s) at hlt
        have hba : FG.adj b a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
        have has : a ≠ s := Finset.ne_of_mem_erase ha
        refine ih b a _ w (by omega) fun hw_a ↦ hw ?_
        exact mem_subtree_inl_inr_of_mem_inr_inl FG hacyc h.1 hbs hbm
          (mem_subtree_inr_inl_of_mem_inl_inr FG hacyc hbs hba has hw_a)
      · rfl
    · rfl

private theorem nullVecFromFactor_mulVec {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0) :
    ∀ n (m : V) (s : F) (val : ℝ),
      subtreeCard FG (.inl m) (.inr s) ≤ n →
      FG.adj m s →
      (canonicalInfoSubtreeMsg FG (.inl m) (.inr s)).prec = 0 →
      FG.J.mulVec (nullVecFromFactor FG hacyc hJ m s val) s + FG.J s m * val = 0 ∧
        ∀ t : F, t ≠ s → FG.J.mulVec (nullVecFromFactor FG hacyc hJ m s val) t = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m s _ hle _ _
    exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inl m) (.inr s)))
  | succ n ih =>
    intro m s val hle hadj hz
    set δ := nullVecFromFactor FG hacyc hJ m s val
    set hex := exists_zero_prec_child_var FG hacyc hJ hadj hz
    set b := Classical.choose hex
    have hb_spec := Classical.choose_spec hex
    have hb_mem : b ∈ (FG.factorNeighbors s).erase m := hb_spec.1
    have hb_prec0 : (canonicalInfoSubtreeMsg FG (.inr s) (.inl b)).prec = 0 := hb_spec.2
    have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb_mem)
    have hbm : b ≠ m := Finset.ne_of_mem_erase hb_mem
    set vb : ℝ := -(FG.J s m / FG.J s b) * val
    have hδ_eq : δ = Function.update (fun w ↦ ∑ a ∈ (FG.varNeighbors b).erase s,
        if _hlt : subtreeCard FG (.inl b) (.inr a) < subtreeCard FG (.inl m) (.inr s) then
          nullVecFromFactor FG hacyc hJ b a vb w
        else 0) b vb := by
      dsimp only [δ]
      rw [nullVecFromFactor]
      simp only [hadj, hz, and_self, ↓reduceDIte]
      rfl
    have hδ_at : ∀ {w : V},
        (∀ a ∈ (FG.varNeighbors b).erase s,
          Sum.inl w ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr a)) →
        w ≠ b → δ w = 0 := by
      intro w hw_not hwb
      rw [hδ_eq, Function.update_of_ne hwb]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      split_ifs with hlt
      · exact nullVecFromFactor_support FG hacyc hJ n b a vb w (by omega) (hw_not a ha)
      · rfl
    have hδ_b : δ b = vb := by
      rw [hδ_eq, Function.update_self]
    have hδ_outside_sub : ∀ {w : V},
        Sum.inl w ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl b) →
        δ w = 0 := by
      intro w hw_not
      have hwb : w ≠ b := fun heq ↦ hw_not (heq ▸ ProbabilityTheory.mem_subtreeVerts_self _ _ _)
      refine hδ_at (fun a ha hwa ↦ hw_not ?_) hwb
      have hba : FG.adj b a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
      have has : a ≠ s := Finset.ne_of_mem_erase ha
      exact mem_subtree_inr_inl_of_mem_inl_inr FG hacyc hbs hba has hwa
    have hmul_sum : ∀ (v : V → ℝ) (f : F),
        FG.J.mulVec v f = ∑ k ∈ FG.factorNeighbors f, FG.J f k * v k := by
      intro v f
      simp only [Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hnot : ¬ FG.adj k f := fun h ↦ hk ((FG.mem_factorNeighbors).mpr h)
      rw [FG.J_support k f hnot, zero_mul]
    refine ⟨?_, ?_⟩
    · rw [hmul_sum δ s, ← Finset.add_sum_erase (FG.factorNeighbors s) _
        (Finset.mem_of_mem_erase hb_mem), hδ_b]
      have hzero_tail : ∑ k ∈ (FG.factorNeighbors s).erase b, FG.J s k * δ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hks : FG.adj k s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hk)
        have hkb : k ≠ b := Finset.ne_of_mem_erase hk
        have hnot_sub :
            Sum.inl k ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl b) := by
          intro hmem
          have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
            ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs)
            ((FG.bipartiteGraph_adj_inr_inl s k).mpr hks)
            (fun heq ↦ hkb (Sum.inl.inj heq).symm)
          exact Set.disjoint_left.mp hdisj hmem (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
        rw [hδ_outside_sub hnot_sub, mul_zero]
      rw [hzero_tail, add_zero]
      dsimp only [vb]
      field_simp [hJ b s hbs]
      ring
    · intro t hts
      by_cases ht_in :
          Sum.inr t ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m) (.inr s)
      · rw [ProbabilityTheory.subtreeVerts_eq_insert_biUnion hacyc
          ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)] at ht_in
        rcases Set.mem_insert_iff.mp ht_in with heq | ht_union
        · exact absurd (Sum.inr.inj heq) hts
        · rw [Set.mem_iUnion₂] at ht_union
          rcases ht_union with ⟨u, ⟨hsu, hum⟩, htu⟩
          cases u with
          | inr a' =>
            rw [FG.bipartiteGraph_adj_inr_inr] at hsu
            exact False.elim hsu
          | inl c =>
            rw [FG.bipartiteGraph_adj_inr_inl] at hsu
            by_cases hcb : c = b
            · rw [hcb] at hsu htu
              rw [ProbabilityTheory.subtreeVerts_eq_insert_biUnion hacyc
                ((FG.bipartiteGraph_adj_inr_inl s b).mpr hsu)] at htu
              rcases Set.mem_insert_iff.mp htu with heq | hta
              · cases heq
              · rw [Set.mem_iUnion₂] at hta
                rcases hta with ⟨v, ⟨hcv, hvs⟩, htv⟩
                cases v with
                | inl w' =>
                  rw [FG.bipartiteGraph_adj_inl_inl] at hcv
                  exact False.elim hcv
                | inr a₀ =>
                  rw [FG.bipartiteGraph_adj_inl_inr] at hcv
                  have has : a₀ ≠ s := fun h ↦ hvs (congrArg Sum.inr h)
                  have ha₀_mem : a₀ ∈ (FG.varNeighbors b).erase s :=
                    Finset.mem_erase.mpr ⟨has, (FG.mem_varNeighbors).mpr hcv⟩
                  have hlt_a₀ :
                      subtreeCard FG (.inl b) (.inr a₀) < subtreeCard FG (.inl m) (.inr s) :=
                    lt_trans
                      (subtreeCard_lt_of_adj FG hacyc
                        ((FG.bipartiteGraph_adj_inr_inl s b).mpr hsu)
                        ((FG.bipartiteGraph_adj_inl_inr b a₀).mpr hcv)
                        (fun h ↦ has (Sum.inr.inj h)))
                      (subtreeCard_lt_of_adj FG hacyc
                        ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
                        ((FG.bipartiteGraph_adj_inr_inl s b).mpr hsu)
                        (fun h ↦ hbm (Sum.inl.inj h)))
                  have ha₀_prec0 : (canonicalInfoSubtreeMsg FG (.inl b) (.inr a₀)).prec = 0 := by
                    rw [canonicalInfoSubtreeMsg_inr_inl FG hacyc hbs,
                      infoVarToFactorUpdate_prec] at hb_prec0
                    have hnn : ∀ a ∈ (FG.varNeighbors b).erase s,
                        0 ≤ (canonicalInfoSubtreeMsg FG (.inl b) (.inr a)).prec := fun a _ ↦
                      InfoGaussianMsg.IsValid.nonneg
                        (canonicalInfoSubtreeMsg_isValid FG (.inl b) (.inr a))
                    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hb_prec0
                    exact hb_prec0 a₀ ha₀_mem
                  have ih_a₀ := ih b a₀ vb (by omega) hcv ha₀_prec0
                  have hδ_on_a₀ : ∀ w : V,
                      Sum.inl w ∈
                        ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr a₀) →
                      δ w = nullVecFromFactor FG hacyc hJ b a₀ vb w := by
                    intro w hw_in
                    have hwc : w ≠ b := fun heq ↦
                      ProbabilityTheory.notMem_subtreeVerts_left hacyc
                        ((FG.bipartiteGraph_adj_inl_inr b a₀).mpr hcv) (heq ▸ hw_in)
                    rw [hδ_eq, Function.update_of_ne hwc]
                    rw [Finset.sum_eq_single a₀]
                    · simp only [hlt_a₀, ↓reduceDIte]
                    · intro a ha ha_ne
                      have hca : FG.adj b a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
                      have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
                        ((FG.bipartiteGraph_adj_inl_inr b a₀).mpr hcv)
                        ((FG.bipartiteGraph_adj_inl_inr b a).mpr hca)
                        (fun h ↦ ha_ne (Sum.inr.inj h).symm)
                      have hw_not_a : Sum.inl w ∉
                          ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr a) :=
                        Set.disjoint_left.mp hdisj hw_in
                      split_ifs with hlt
                      · exact nullVecFromFactor_support FG hacyc hJ n b a vb w (by omega) hw_not_a
                      · rfl
                    · intro hnot; exact absurd ha₀_mem hnot
                  by_cases hta₀ : t = a₀
                  · subst hta₀
                    have hc_mem : b ∈ FG.factorNeighbors t := (FG.mem_factorNeighbors).mpr hcv
                    rw [hmul_sum δ t, ← Finset.add_sum_erase (FG.factorNeighbors t) _ hc_mem,
                      hδ_b]
                    have hmul_sub :
                        ∑ k ∈ (FG.factorNeighbors t).erase b, FG.J t k * δ k =
                          FG.J.mulVec (nullVecFromFactor FG hacyc hJ b t vb) t := by
                      have hsub_eq :
                          ∑ k ∈ (FG.factorNeighbors t).erase b, FG.J t k * δ k =
                            ∑ k ∈ (FG.factorNeighbors t).erase b,
                              FG.J t k * nullVecFromFactor FG hacyc hJ b t vb k := by
                        refine Finset.sum_congr rfl fun k hk ↦ ?_
                        have hkt : FG.adj k t :=
                          (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hk)
                        have hkc : k ≠ b := Finset.ne_of_mem_erase hk
                        have hk_in : Sum.inl k ∈
                            ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr t) :=
                          ProbabilityTheory.mem_subtreeVerts_of_adj hacyc
                            ((FG.bipartiteGraph_adj_inl_inr b t).mpr hcv)
                            (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
                            ((FG.bipartiteGraph_adj_inr_inl t k).mpr hkt)
                            (fun h ↦ hkc (Sum.inl.inj h))
                        rw [hδ_on_a₀ k hk_in]
                      rw [hsub_eq, hmul_sum _ t,
                        ← Finset.add_sum_erase (FG.factorNeighbors t) _ hc_mem]
                      have hzero_c :
                          nullVecFromFactor FG hacyc hJ b t vb b = 0 :=
                        nullVecFromFactor_support FG hacyc hJ n b t vb b (by omega)
                          (ProbabilityTheory.notMem_subtreeVerts_left hacyc
                            ((FG.bipartiteGraph_adj_inl_inr b t).mpr hcv))
                      rw [hzero_c, mul_zero, zero_add]
                    rw [hmul_sub, add_comm]
                    exact ih_a₀.1
                  · have hct_not : ¬ FG.adj b t := by
                      intro hadj_ct
                      have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
                        ((FG.bipartiteGraph_adj_inl_inr b a₀).mpr hcv)
                        ((FG.bipartiteGraph_adj_inl_inr b t).mpr hadj_ct)
                        (fun h ↦ hta₀ (Sum.inr.inj h).symm)
                      exact Set.disjoint_left.mp hdisj htv
                        (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
                    have hmul_eq :
                        FG.J.mulVec δ t =
                          FG.J.mulVec (nullVecFromFactor FG hacyc hJ b a₀ vb) t := by
                      rw [hmul_sum δ t, hmul_sum _ t]
                      refine Finset.sum_congr rfl fun k hk ↦ ?_
                      have hkt : FG.adj k t := (FG.mem_factorNeighbors).mp hk
                      have hkc : k ≠ b := fun heq ↦ hct_not (heq ▸ hkt)
                      have hk_in : Sum.inl k ∈
                          ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl b) (.inr a₀) :=
                        ProbabilityTheory.mem_subtreeVerts_of_adj hacyc
                          ((FG.bipartiteGraph_adj_inl_inr b a₀).mpr hcv) htv
                          ((FG.bipartiteGraph_adj_inr_inl t k).mpr hkt)
                          (fun h ↦ hkc (Sum.inl.inj h))
                      rw [hδ_on_a₀ k hk_in]
                    rw [hmul_eq]
                    exact ih_a₀.2 t hta₀
            · rw [hmul_sum δ t]
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hkt : FG.adj k t := (FG.mem_factorNeighbors).mp hk
              have hk_c : Sum.inl k ∈
                  ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl c) :=
                ProbabilityTheory.mem_subtreeVerts_of_adj hacyc
                  ((FG.bipartiteGraph_adj_inr_inl s c).mpr hsu) htu
                  ((FG.bipartiteGraph_adj_inr_inl t k).mpr hkt) (by simp)
              have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
                ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs)
                ((FG.bipartiteGraph_adj_inr_inl s c).mpr hsu)
                (fun h ↦ hcb (Sum.inl.inj h).symm)
              have hk_not_b : Sum.inl k ∉
                  ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inr s) (.inl b) :=
                Set.disjoint_right.mp hdisj hk_c
              rw [hδ_outside_sub hk_not_b, mul_zero]
      · rw [hmul_sum δ t]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkt : FG.adj k t := (FG.mem_factorNeighbors).mp hk
        have hk_not := notMem_subtree_of_adj_of_notMem FG hacyc
          ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
          ((FG.bipartiteGraph_adj_inl_inr k t).mpr hkt) (by simp) ht_in
        dsimp only [δ]
        rw [nullVecFromFactor_support FG hacyc hJ (subtreeCard FG (.inl m) (.inr s))
          m s val k le_rfl hk_not, mul_zero]

private theorem canonicalInfoSubtree_marginal_prec_pos {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hJ_inj : Function.Injective FG.J.mulVec)
    (m₀ : V) :
    0 < (infoMarginal FG (fun a n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr a)) m₀).prec := by
  classical
  have hacyc : FG.bipartiteGraph.IsAcyclic := SimpleGraph.IsTree.isAcyclic htree
  have hnn : ∀ s ∈ FG.varNeighbors m₀,
      0 ≤ (canonicalInfoSubtreeMsg FG (.inl m₀) (.inr s)).prec := fun s _ ↦
    InfoGaussianMsg.IsValid.nonneg (canonicalInfoSubtreeMsg_isValid FG (.inl m₀) (.inr s))
  have hmar_nn :
      0 ≤ (infoMarginal FG (fun a n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr a)) m₀).prec := by
    rw [infoMarginal_prec]
    exact Finset.sum_nonneg hnn
  by_contra hnot
  have hmar_zero :
      (infoMarginal FG (fun a n ↦ canonicalInfoSubtreeMsg FG (.inl n) (.inr a)) m₀).prec = 0 :=
    le_antisymm (le_of_not_gt hnot) hmar_nn
  rw [infoMarginal_prec, Finset.sum_eq_zero_iff_of_nonneg hnn] at hmar_zero
  set δ₀ : V → ℝ := Function.update
    (fun w ↦ ∑ s ∈ FG.varNeighbors m₀, nullVecFromFactor FG hacyc hJ m₀ s 1 w) m₀ 1
  have hδ₀_m₀ : δ₀ m₀ = 1 := Function.update_self _ _ _
  have hδ₀_sub : ∀ {s : F} {w : V},
      s ∈ FG.varNeighbors m₀ →
      Sum.inl w ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m₀) (.inr s) →
      δ₀ w = nullVecFromFactor FG hacyc hJ m₀ s 1 w := by
    intro s w hs hw_in
    have hs_adj : FG.adj m₀ s := (FG.mem_varNeighbors).mp hs
    have hwm₀ : w ≠ m₀ := fun heq ↦
      ProbabilityTheory.notMem_subtreeVerts_left hacyc
        ((FG.bipartiteGraph_adj_inl_inr m₀ s).mpr hs_adj) (heq ▸ hw_in)
    dsimp only [δ₀]
    rw [Function.update_of_ne hwm₀]
    rw [Finset.sum_eq_single s]
    · intro s' hs' hs'_ne
      have hs'_adj : FG.adj m₀ s' := (FG.mem_varNeighbors).mp hs'
      have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
        ((FG.bipartiteGraph_adj_inl_inr m₀ s).mpr hs_adj)
        ((FG.bipartiteGraph_adj_inl_inr m₀ s').mpr hs'_adj)
        (fun h ↦ hs'_ne (Sum.inr.inj h).symm)
      have hw_not :
          Sum.inl w ∉ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m₀) (.inr s') :=
        Set.disjoint_left.mp hdisj hw_in
      exact nullVecFromFactor_support FG hacyc hJ _ m₀ s' 1 w le_rfl hw_not
    · intro hnot_s; exact absurd hs hnot_s
  have hmul_sum : ∀ (v : V → ℝ) (f : F),
      FG.J.mulVec v f = ∑ k ∈ FG.factorNeighbors f, FG.J f k * v k := by
    intro v f
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬ FG.adj k f := fun h ↦ hk ((FG.mem_factorNeighbors).mpr h)
    rw [FG.J_support k f hnot, zero_mul]
  have hker : FG.J.mulVec δ₀ = 0 := by
    ext t
    rw [Pi.zero_apply]
    have ht_reach : Sum.inr t ∈ {z : V ⊕ F | FG.bipartiteGraph.Reachable (.inl m₀) z} :=
      htree.connected (.inl m₀) (.inr t)
    rw [ProbabilityTheory.reachable_eq_insert_biUnion] at ht_reach
    rcases Set.mem_insert_iff.mp ht_reach with heq | ht_union
    · cases heq
    · rw [Set.mem_iUnion₂] at ht_union
      rcases ht_union with ⟨u, hu, htu⟩
      cases u with
      | inl m' =>
        rw [Set.mem_ofPred_eq, FG.bipartiteGraph_adj_inl_inl] at hu
        exact False.elim hu
      | inr s =>
        rw [Set.mem_ofPred_eq, FG.bipartiteGraph_adj_inl_inr] at hu
        have hs_mem : s ∈ FG.varNeighbors m₀ := (FG.mem_varNeighbors).mpr hu
        have hstep := nullVecFromFactor_mulVec FG hacyc hJ
          (subtreeCard FG (.inl m₀) (.inr s)) m₀ s 1 le_rfl hu (hmar_zero s hs_mem)
        by_cases hts : t = s
        · subst hts
          have hm₀_mem : m₀ ∈ FG.factorNeighbors t := (FG.mem_factorNeighbors).mpr hu
          rw [hmul_sum δ₀ t, ← Finset.add_sum_erase (FG.factorNeighbors t) _ hm₀_mem, hδ₀_m₀,
            mul_one]
          have htail_eq :
              ∑ k ∈ (FG.factorNeighbors t).erase m₀, FG.J t k * δ₀ k =
                FG.J.mulVec (nullVecFromFactor FG hacyc hJ m₀ t 1) t := by
            have hsub :
                ∑ k ∈ (FG.factorNeighbors t).erase m₀, FG.J t k * δ₀ k =
                  ∑ k ∈ (FG.factorNeighbors t).erase m₀,
                    FG.J t k * nullVecFromFactor FG hacyc hJ m₀ t 1 k := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkt : FG.adj k t := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hk)
              have hkm : k ≠ m₀ := Finset.ne_of_mem_erase hk
              have hk_in :
                  Sum.inl k ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m₀) (.inr t) :=
                ProbabilityTheory.mem_subtreeVerts_of_adj hacyc
                  ((FG.bipartiteGraph_adj_inl_inr m₀ t).mpr hu)
                  (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
                  ((FG.bipartiteGraph_adj_inr_inl t k).mpr hkt)
                  (fun h ↦ hkm (Sum.inl.inj h))
              rw [hδ₀_sub hs_mem hk_in]
            rw [hsub, hmul_sum _ t, ← Finset.add_sum_erase (FG.factorNeighbors t) _ hm₀_mem]
            have hz0 : nullVecFromFactor FG hacyc hJ m₀ t 1 m₀ = 0 :=
              nullVecFromFactor_support FG hacyc hJ _ m₀ t 1 m₀ le_rfl
                (ProbabilityTheory.notMem_subtreeVerts_left hacyc
                  ((FG.bipartiteGraph_adj_inl_inr m₀ t).mpr hu))
            rw [hz0, mul_zero, zero_add]
          rw [htail_eq]
          linarith [hstep.1]
        · have hm₀_not : ¬ FG.adj m₀ t := by
            intro hadj_mt
            have hdisj := ProbabilityTheory.subtreeVerts_disjoint_of_ne hacyc
              ((FG.bipartiteGraph_adj_inl_inr m₀ s).mpr hu)
              ((FG.bipartiteGraph_adj_inl_inr m₀ t).mpr hadj_mt)
              (fun h ↦ hts (Sum.inr.inj h).symm)
            exact Set.disjoint_left.mp hdisj htu (ProbabilityTheory.mem_subtreeVerts_self _ _ _)
          have hmul_eq :
              FG.J.mulVec δ₀ t = FG.J.mulVec (nullVecFromFactor FG hacyc hJ m₀ s 1) t := by
            rw [hmul_sum δ₀ t, hmul_sum _ t]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkt : FG.adj k t := (FG.mem_factorNeighbors).mp hk
            have hkm : k ≠ m₀ := fun heq ↦ hm₀_not (heq ▸ hkt)
            have hk_in :
                Sum.inl k ∈ ProbabilityTheory.subtreeVerts FG.bipartiteGraph (.inl m₀) (.inr s) :=
              ProbabilityTheory.mem_subtreeVerts_of_adj hacyc
                ((FG.bipartiteGraph_adj_inl_inr m₀ s).mpr hu) htu
                ((FG.bipartiteGraph_adj_inr_inl t k).mpr hkt)
                (fun h ↦ hkm (Sum.inl.inj h))
            rw [hδ₀_sub hs_mem hk_in]
          rw [hmul_eq]
          exact hstep.2 t hts
  have hδ₀_zero : δ₀ = 0 := hJ_inj (hker.trans (Matrix.mulVec_zero _).symm)
  have hcontra := congrFun hδ₀_zero m₀
  rw [hδ₀_m₀, Pi.zero_apply] at hcontra
  exact one_ne_zero hcontra

/-- **Exactness of Canonical Gaussian BP on Tree Factor Graphs**: on any tree linear-Gaussian
factor graph with nonzero edge Jacobian entries and full-column-rank Jacobian (`Injective
FG.J.mulVec`) — without requiring every variable node to have degree `≥ 2` or positive initial
precisions — after `k ≥ Fintype.card V + Fintype.card F` synchronous canonical BP iterations from
any initialization `init`, the marginal means solve the Gauss-Newton weighted normal equations. -/
theorem tree_infoBp_exact_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hJ_inj : Function.Injective FG.J.mulVec)
    (init : InfoBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    SatisfiesNormalEq FG.J FG.v FG.r (infoMarginalMean FG (infoBpIterate FG init k)) := by
  obtain ⟨hvalid, hfix_v2f, hfix_f2v, hmar_eq⟩ := tree_infoBp_isFixedPoint FG htree init hk
  refine infoBpFixedPoint_solves_normalEq FG hJ hvalid ?_ hfix_v2f hfix_f2v
  intro m
  rw [hmar_eq m]
  exact canonicalInfoSubtree_marginal_prec_pos FG htree hJ hJ_inj m

/-- On any tree linear-Gaussian factor graph with nonzero edge Jacobian entries and full-column-rank
Jacobian, after `k ≥ Fintype.card V + Fintype.card F` synchronous canonical BP iterations from any
initialization, the marginal means globally minimize the linearized WLS objective over
`Set.univ`. -/
theorem tree_infoBp_isMinOn_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hJ_inj : Function.Injective FG.J.mulVec)
    (init : InfoBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    IsMinOn (wlsObjective FG.r FG.v FG.J) Set.univ
      (infoMarginalMean FG (infoBpIterate FG init k)) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq FG.hv FG.J _).mpr
    (tree_infoBp_exact_wls FG htree hJ hJ_inj init hk)

/-! ### 4. Variance-Form Tree Exactness Corollaries (Degree-2 Case) -/

/-- Canonical directed subtree Gaussian message in variance form along edge `v → u` in a factor
graph, defined by well-founded recursion on `subtreeCard FG u v`. -/
def canonicalSubtreeMsg {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj] :
    V ⊕ F → V ⊕ F → GaussianMsg
  | .inr s, .inl m =>
    { mean := aggMean ((FG.varNeighbors m).erase s)
        (fun a ↦
          if _h : subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) then
            (canonicalSubtreeMsg FG (.inl m) (.inr a)).mean
          else 0)
        (fun a ↦
          if _h : subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) then
            (canonicalSubtreeMsg FG (.inl m) (.inr a)).var
          else 0)
      var := aggVariance ((FG.varNeighbors m).erase s)
        (fun a ↦
          if _h : subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) then
            (canonicalSubtreeMsg FG (.inl m) (.inr a)).var
          else 0) }
  | .inl m, .inr s =>
    { mean := factorToVarMean (FG.r s) (FG.J s m) ((FG.factorNeighbors s).erase m)
        (fun b ↦ FG.J s b)
        (fun b ↦
          if _h : subtreeCard FG (.inr s) (.inl b) < subtreeCard FG (.inl m) (.inr s) then
            (canonicalSubtreeMsg FG (.inr s) (.inl b)).mean
          else 0)
      var := factorToVarVariance (FG.v s) (FG.J s m) ((FG.factorNeighbors s).erase m)
        (fun b ↦ FG.J s b)
        (fun b ↦
          if _h : subtreeCard FG (.inr s) (.inl b) < subtreeCard FG (.inl m) (.inr s) then
            (canonicalSubtreeMsg FG (.inr s) (.inl b)).var
          else 0) }
  | .inl _, .inl _ => { mean := 0, var := 0 }
  | .inr _, .inr _ => { mean := 0, var := 0 }
termination_by u v => subtreeCard FG u v
decreasing_by
  all_goals assumption

theorem canonicalSubtreeMsg_inr_inl {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic) {m : V} {s : F} (hadj : FG.adj m s) :
    canonicalSubtreeMsg FG (.inr s) (.inl m) =
      varToFactorUpdate FG (fun a n ↦ canonicalSubtreeMsg FG (.inl n) (.inr a)) m s := by
  have hlt : ∀ a ∈ (FG.varNeighbors m).erase s,
      subtreeCard FG (.inl m) (.inr a) < subtreeCard FG (.inr s) (.inl m) := by
    intro a ha
    have hma : FG.adj m a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
    have hne : a ≠ s := Finset.ne_of_mem_erase ha
    exact subtreeCard_lt_of_adj FG hacyc ((FG.bipartiteGraph_adj_inr_inl s m).mpr hadj)
      ((FG.bipartiteGraph_adj_inl_inr m a).mpr hma) (fun h ↦ hne (Sum.inr.inj h))
  rw [canonicalSubtreeMsg]
  ext <;> simp only [varToFactorUpdate_mean, varToFactorUpdate_var, aggMean_def, aggVariance_def]
  · congr 1
    · refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt a ha))),
        dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt a ha)))]
    · congr 1
      refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt a ha)))]
  · congr 1
    refine Finset.sum_congr rfl (fun a ha ↦ ?_)
    rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt a ha)))]

theorem canonicalSubtreeMsg_inl_inr {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic) {m : V} {s : F} (hadj : FG.adj m s) :
    canonicalSubtreeMsg FG (.inl m) (.inr s) =
      factorToVarUpdate FG (fun b a ↦ canonicalSubtreeMsg FG (.inr a) (.inl b)) s m := by
  have hlt : ∀ b ∈ (FG.factorNeighbors s).erase m,
      subtreeCard FG (.inr s) (.inl b) < subtreeCard FG (.inl m) (.inr s) := by
    intro b hb
    have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
    have hne : b ≠ m := Finset.ne_of_mem_erase hb
    exact subtreeCard_lt_of_adj FG hacyc ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
      ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs) (fun h ↦ hne (Sum.inl.inj h))
  rw [canonicalSubtreeMsg]
  ext <;>
    simp only [factorToVarUpdate_mean, factorToVarUpdate_var,
      factorToVarMean_def, factorToVarVariance_def]
  · congr 2
    refine Finset.sum_congr rfl (fun b hb ↦ ?_)
    rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt b hb)))]
  · congr 2
    refine Finset.sum_congr rfl (fun b hb ↦ ?_)
    rw [dite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hlt b hb)))]

private theorem bpIterate_eq_canonicalSubtreeMsg {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hacyc : FG.bipartiteGraph.IsAcyclic)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    (init : GaussianBPMessages V F) (n : ℕ) :
    ∀ k ≥ n,
      (∀ m s, FG.adj m s → subtreeCard FG (.inr s) (.inl m) ≤ n →
        (bpIterate FG init k).varToFactor m s = canonicalSubtreeMsg FG (.inr s) (.inl m) ∧
          0 < (canonicalSubtreeMsg FG (.inr s) (.inl m)).var) ∧
      (∀ s m, FG.adj m s → subtreeCard FG (.inl m) (.inr s) ≤ n →
        (bpIterate FG init k).factorToVar s m = canonicalSubtreeMsg FG (.inl m) (.inr s) ∧
          0 < (canonicalSubtreeMsg FG (.inl m) (.inr s)).var) := by
  induction n with
  | zero =>
    intro k _
    refine ⟨fun m s _ hle ↦ ?_, fun s m _ hle ↦ ?_⟩
    · exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inr s) (.inl m)))
    · exact absurd hle (Nat.not_le_of_gt (subtreeCard_pos FG (.inl m) (.inr s)))
  | succ n ih =>
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨ih_v2f, ih_f2v⟩ := ih k' (Nat.succ_le_succ_iff.mp hk)
    refine ⟨fun m s hadj hle ↦ ?_, fun s m hadj hle ↦ ?_⟩
    · have hchild : ∀ a ∈ (FG.varNeighbors m).erase s,
          (bpIterate FG init k').factorToVar a m = canonicalSubtreeMsg FG (.inl m) (.inr a) ∧
            0 < (canonicalSubtreeMsg FG (.inl m) (.inr a)).var := by
        intro a ha
        have hma : FG.adj m a := (FG.mem_varNeighbors).mp (Finset.mem_of_mem_erase ha)
        have hne : a ≠ s := Finset.ne_of_mem_erase ha
        have hlt := subtreeCard_lt_of_adj FG hacyc
          ((FG.bipartiteGraph_adj_inr_inl s m).mpr hadj)
          ((FG.bipartiteGraph_adj_inl_inr m a).mpr hma) (fun h ↦ hne (Sum.inr.inj h))
        exact ih_f2v a m hma (by omega)
      have heq : (bpIterate FG init (k' + 1)).varToFactor m s =
          canonicalSubtreeMsg FG (.inr s) (.inl m) := by
        rw [bpIterate_succ, bpStep_varToFactor, canonicalSubtreeMsg_inr_inl FG hacyc hadj]
        ext <;>
          simp only [varToFactorUpdate_mean, varToFactorUpdate_var, aggMean_def, aggVariance_def]
        · congr 1
          · refine Finset.sum_congr rfl (fun a ha ↦ ?_)
            rw [(hchild a ha).1]
          · congr 1
            refine Finset.sum_congr rfl (fun a ha ↦ ?_)
            rw [(hchild a ha).1]
        · congr 1
          refine Finset.sum_congr rfl (fun a ha ↦ ?_)
          rw [(hchild a ha).1]
      refine ⟨heq, ?_⟩
      rw [canonicalSubtreeMsg_inr_inl FG hacyc hadj]
      exact varToFactorUpdate_var_pos FG (hdeg2 m s hadj) (fun a ha ↦ (hchild a ha).2)
    · have hchild : ∀ b ∈ (FG.factorNeighbors s).erase m,
          (bpIterate FG init k').varToFactor b s = canonicalSubtreeMsg FG (.inr s) (.inl b) ∧
            0 < (canonicalSubtreeMsg FG (.inr s) (.inl b)).var := by
        intro b hb
        have hbs : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
        have hne : b ≠ m := Finset.ne_of_mem_erase hb
        have hlt := subtreeCard_lt_of_adj FG hacyc
          ((FG.bipartiteGraph_adj_inl_inr m s).mpr hadj)
          ((FG.bipartiteGraph_adj_inr_inl s b).mpr hbs) (fun h ↦ hne (Sum.inl.inj h))
        exact ih_v2f b s hbs (by omega)
      have heq : (bpIterate FG init (k' + 1)).factorToVar s m =
          canonicalSubtreeMsg FG (.inl m) (.inr s) := by
        rw [bpIterate_succ, bpStep_factorToVar, canonicalSubtreeMsg_inl_inr FG hacyc hadj]
        ext <;>
          simp only [factorToVarUpdate_mean, factorToVarUpdate_var,
            factorToVarMean_def, factorToVarVariance_def]
        · congr 2
          refine Finset.sum_congr rfl (fun b hb ↦ ?_)
          rw [(hchild b hb).1]
        · congr 2
          refine Finset.sum_congr rfl (fun b hb ↦ ?_)
          rw [(hchild b hb).1]
      refine ⟨heq, ?_⟩
      rw [canonicalSubtreeMsg_inl_inr FG hacyc hadj]
      exact factorToVarUpdate_var_pos FG (hJ m s hadj) (fun b hb ↦ (hchild b hb).2)

/-- **Finite-Time Fixed-Point Theorem on Degree-2 Trees (Variance Form)**: on any tree
linear-Gaussian factor graph without singly-connected variable leaves, after
`k ≥ Fintype.card V + Fintype.card F` synchronous variance-form BP iterations, all message variances
are strictly positive and the message profile is an exact fixed point on every edge. -/
theorem tree_bp_isFixedPoint {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    (init : GaussianBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    (bpIterate FG init k).IsPositiveVar FG ∧
      (∀ m a, FG.adj m a →
        (bpIterate FG init k).varToFactor m a =
          varToFactorUpdate FG (bpIterate FG init k).factorToVar m a) ∧
      (∀ a m, FG.adj m a →
        (bpIterate FG init k).factorToVar a m =
          factorToVarUpdate FG (bpIterate FG init k).varToFactor a m) := by
  set N := Fintype.card V + Fintype.card F
  have hacyc : FG.bipartiteGraph.IsAcyclic := SimpleGraph.IsTree.isAcyclic htree
  obtain ⟨hk_v2f, hk_f2v⟩ :=
    bpIterate_eq_canonicalSubtreeMsg FG hacyc hJ hdeg2 init N k hk
  obtain ⟨hk1_v2f, hk1_f2v⟩ :=
    bpIterate_eq_canonicalSubtreeMsg FG hacyc hJ hdeg2 init N (k + 1) (by omega)
  refine ⟨?_, fun m a hadj ↦ ?_, fun a m hadj ↦ ?_⟩
  · rw [GaussianBPMessages.isPositiveVar_def]
    intro m a hadj
    have h1 := hk_v2f m a hadj (subtreeCard_le_card FG _ _)
    have h2 := hk_f2v a m hadj (subtreeCard_le_card FG _ _)
    exact ⟨h1.1 ▸ h1.2, h2.1 ▸ h2.2⟩
  · have h1 := hk_v2f m a hadj (subtreeCard_le_card FG _ _)
    have h2 := hk1_v2f m a hadj (subtreeCard_le_card FG _ _)
    rw [bpIterate_succ, bpStep_varToFactor] at h2
    exact h1.1.trans h2.1.symm
  · have h1 := hk_f2v a m hadj (subtreeCard_le_card FG _ _)
    have h2 := hk1_f2v a m hadj (subtreeCard_le_card FG _ _)
    rw [bpIterate_succ, bpStep_factorToVar] at h2
    exact h1.1.trans h2.1.symm

private theorem varNeighbors_nonempty_of_tree {V F : Type*}
    [Fintype F] [Nonempty F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree) (m : V) :
    (FG.varNeighbors m).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty F›
  obtain ⟨p⟩ := htree.connected (.inl m) (.inr a₀)
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
  have hadj := p.adj_snd hnil
  cases h : p.snd with
  | inl m' =>
    rw [h, FG.bipartiteGraph_adj_inl_inl] at hadj
    exact False.elim hadj
  | inr a' =>
    rw [h, FG.bipartiteGraph_adj_inl_inr] at hadj
    exact ⟨a', (FG.mem_varNeighbors).mpr hadj⟩

/-- Variance-form exactness of Gaussian BP on nonempty-factor degree-2 tree factor graphs. -/
theorem tree_bp_exact_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Nonempty F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    (init : GaussianBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    SatisfiesNormalEq FG.J FG.v FG.r (bpMarginalMean FG (bpIterate FG init k)) := by
  obtain ⟨hpos, hfix_v2f, hfix_f2v⟩ := tree_bp_isFixedPoint FG htree hJ hdeg2 init hk
  exact bpFixedPoint_solves_normalEq FG hJ (varNeighbors_nonempty_of_tree FG htree)
    hpos hfix_v2f hfix_f2v

/-- Global WLS optimality of variance-form Gaussian BP on nonempty-factor degree-2 trees. -/
theorem tree_bp_isMinOn_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Nonempty F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (htree : FG.bipartiteGraph.IsTree)
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg2 : ∀ m a, FG.adj m a → ((FG.varNeighbors m).erase a).Nonempty)
    (init : GaussianBPMessages V F)
    {k : ℕ} (hk : Fintype.card V + Fintype.card F ≤ k) :
    IsMinOn (wlsObjective FG.r FG.v FG.J) Set.univ (bpMarginalMean FG (bpIterate FG init k)) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq FG.hv FG.J _).mpr
    (tree_bp_exact_wls FG htree hJ hdeg2 init hk)

end Papers.arxiv_1605_08336
