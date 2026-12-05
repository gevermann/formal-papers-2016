module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Aborot, Henry Adorna, Jhoirene
   Clemente, "On Self-Reducibility and Reoptimization of Closest Substring Problem",
   arXiv:1603.02457, https://arxiv.org/abs/1603.02457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1603_02457.ReoptHardnessGadgets
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP-Hardness of CSP and Reoptimization (`Reopt-CSP_{M_+}` and `Reopt-CSP_{M_{k^+}}`)

This module formalizes **Theorem 2** (`thm:hard`, `main.tex:247–258`) and its `M_{k^+}`
generalization (`main.tex:343`) from Aborot, Adorna, and Clemente,
*"On Self-Reducibility and Reoptimization of Closest Substring Problem"* (`arXiv:1603.02457`).

We prove NP-hardness directly from `Cslib.Complexity.CookLevin.SAT_npHard` via a polynomial-time
many-one reduction `SAT ≤_P Reopt-CSP_{M_{k^+}}` for every fixed `k ≥ 1`, and specialize `k = 1`
to obtain NP-hardness of both `Reopt-CSP_{M_+}` and `CSP`. Combining `cspDecision_npHard` with
the paper's iterative Cook/Turing reduction `cspDecision_mem_P_of_polyTime_reoptSolver` from
`EncodedCSP.lean` also formalizes the paper's exact contradiction argument (`main.tex:251–258`):
any polynomial-time exact solver for `Reopt-CSP_{M_+}` places every problem in `NP` inside `P`.

## Main definitions

* `Papers.arxiv_1603_02457.satToReoptCSPKPlus`: polynomial-time many-one reduction from `SAT`
  to `ReoptCSPKPlusDecision k` for any fixed `k ≥ 1`.
* `Papers.arxiv_1603_02457.satToReoptCSPPlus`: `k = 1` specialization reducing `SAT` to
  `ReoptCSPPlusDecision`.
* `Papers.arxiv_1603_02457.satToCSP`: induced reduction from `SAT` to `CSPDecision`.

## Main results

* `Papers.arxiv_1603_02457.reoptCSPKPlusDecision_npHard`: `Reopt-CSP_{M_{k^+}}` is NP-hard
  for every fixed `k ≥ 1` (`main.tex:343`).
* `Papers.arxiv_1603_02457.reoptCSPPlusDecision_npHard`: **Theorem 2** (`thm:hard`,
  `main.tex:247`), `Reopt-CSP_{M_+}` is NP-hard under polynomial-time many-one reductions.
* `Papers.arxiv_1603_02457.cspDecision_npHard`: `CSPDecision` is NP-hard (`main.tex:249`).
* `Papers.arxiv_1603_02457.reoptCSPPlus_polyTime_implies_NP_subset_P`: paper's Cook/Turing
  argument for **Theorem 2** (`main.tex:251–258`).
-/

public section

namespace Papers.arxiv_1603_02457

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Reductions `satToReoptCSPKPlus`, `satToReoptCSPPlus`, and `satToCSP` -/

/-- Polynomial-time many-one reduction from `SAT` to `ReoptCSPKPlusDecision k` (for `k ≥ 1`). -/
@[expose] def satToReoptCSPKPlus (k : ℕ) (φ : CNF ℕ) : EncodedReoptKPlus × ℕ :=
  if φ.isEmpty then
    (⟨⟨[[9]], 1⟩, [9], (List.range k).map fun t ↦ [10 + t]⟩, k)
  else if φ.any List.isEmpty then
    (⟨⟨[[9]], 1⟩, [9], (List.range k).map fun t ↦ [10 + t]⟩, 0)
  else
    let vars := φ.distinctVars
    let N := vars.length
    let m := φ.length
    let cMax := φ.vars.length
    let W := m * N + k * N + 2
    let K := W * N + m * (N - 1) + k * N
    let A := 2 * K + 2
    let l := A + N
    let anchors0 := (List.range W).map fun idx ↦ anchorSeq 0 A N cMax (10 + 2 * idx)
    let anchors1 := (List.range W).map fun idx ↦ anchorSeq 1 A N cMax (10 + 2 * idx + 1)
    let clauses := φ.zipIdx.map fun p ↦ clauseSeq vars A cMax (10 + 2 * W + p.2) p.1
    let extra := (List.range k).map fun t ↦ addedSeq A N cMax (10 + 2 * W + m + t)
    (⟨⟨anchors0 ++ anchors1 ++ clauses, l⟩, List.replicate l 9, extra⟩, K)

/-- `k = 1` specialization reducing `SAT` to `ReoptCSPPlusDecision`. -/
@[expose] def satToReoptCSPPlus (φ : CNF ℕ) : EncodedReoptPlus × ℕ :=
  let res := satToReoptCSPKPlus 1 φ
  (⟨res.1.orig, res.1.optPat, res.1.extra.headD []⟩, res.2)

/-- Induced reduction from `SAT` to `CSPDecision`. -/
@[expose] def satToCSP (φ : CNF ℕ) : EncodedCSPInstance × ℕ :=
  let res := satToReoptCSPPlus φ
  (⟨res.1.orig.seqs ++ [res.1.newSeq], res.1.orig.patLen⟩, res.2)

/-! ### Sum and uniqueness helpers -/

private theorem list_sum_map_le_const {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

private theorem list_sum_map_ge_const {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

private theorem list_sum_map_eq_all {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (hge : ∀ x ∈ xs, c ≤ f x) (hsum : (xs.map f).sum ≤ xs.length * c) :
    ∀ x ∈ xs, f x = c := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hsum
    have h1 := hge x List.mem_cons_self
    have htail_ge := list_sum_map_ge_const xs f c fun y hy ↦ hge y (List.mem_cons_of_mem x hy)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (fun z hz ↦ hge z (List.mem_cons_of_mem x hz)) (by omega) y hy'

private theorem nodup_of_getElem_inj {α : Type*} (xs : List (List α)) (idx : ℕ)
    (hidx : ∀ s ∈ xs, idx < s.length)
    (hinj : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      xs[i][idx]'(hidx _ (List.getElem_mem hi)) = xs[j][idx]'(hidx _ (List.getElem_mem hj)) →
      i = j) :
    xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  exact hinj i j hi hj (by simp [heq])

/-! ### Unconditional structural validity of `satToReoptCSPKPlus` -/

private theorem trivial_instance_valid (k : ℕ) :
    let q : EncodedReoptKPlus := ⟨⟨[[9]], 1⟩, [9], (List.range k).map fun t ↦ [10 + t]⟩
    q.orig.WellFormed ∧ q.orig.IsOptPat q.optPat ∧ q.extra.length = k ∧
      q.extra.Nodup ∧ (∀ s ∈ q.extra, s ∉ q.orig.seqs) ∧
      ∃ n, q.orig.patLen ≤ n ∧ (∀ s ∈ q.orig.seqs, s.length = n) ∧
        (∀ s ∈ q.extra, s.length = n) := by
  dsimp only
  refine ⟨⟨by simp, ⟨1, le_rfl, by simp⟩, by simp⟩, ?_, by simp, ?_, ?_,
    ⟨1, le_rfl, by simp, fun s hs ↦ ?_⟩⟩
  · refine ⟨rfl, fun w _ ↦ ?_⟩
    have hd0 : listBestAlignDist 1 [9] [9] = 0 := by
      have hle := listBestAlignDist_le (l := 1) (s := [9]) (v := [9]) (p := 0) (Nat.succ_pos _)
      simp only [List.drop_zero] at hle
      have h0 : listHammingDist [9] ([9].take 1) = 0 := by decide
      omega
    rw [encodedPatternCost_eq_sum]
    simp [hd0]
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ heq
    simp at heq
    omega
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
    simp only [List.mem_singleton]
    intro heq
    have : 10 + t = 9 := by simpa using heq
    omega
  · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
    rfl

private theorem main_seqs_nodup (vars : List ℕ) (A cMax W k : ℕ) (φ : CNF ℕ)
    (hcMax_pos : 1 ≤ cMax) (hl_pos : 1 ≤ A + vars.length)
    (hC_ne : ∀ C ∈ φ, C ≠ []) (hC_le : ∀ C ∈ φ, C.length ≤ cMax) :
    let N := vars.length
    let m := φ.length
    let anchors0 := (List.range W).map fun idx ↦ anchorSeq 0 A N cMax (10 + 2 * idx)
    let anchors1 := (List.range W).map fun idx ↦ anchorSeq 1 A N cMax (10 + 2 * idx + 1)
    let clauses := φ.zipIdx.map fun p ↦ clauseSeq vars A cMax (10 + 2 * W + p.2) p.1
    let extra := (List.range k).map fun t ↦ addedSeq A N cMax (10 + 2 * W + m + t)
    ((anchors0 ++ anchors1 ++ clauses) ++ extra).Nodup := by
  intro N m anchors0 anchors1 clauses extra
  set l := A + N
  have hlen_a0 : anchors0.length = W := by simp [anchors0]
  have hlen_a1 : anchors1.length = W := by simp [anchors1]
  have hlen_cl : clauses.length = m := by simp [clauses, m]
  have hlen_ex : extra.length = k := by simp [extra]
  have hflat : (anchors0 ++ anchors1 ++ clauses) ++ extra =
      anchors0 ++ (anchors1 ++ (clauses ++ extra)) := by
    simp [List.append_assoc]
  rw [hflat]
  set all := anchors0 ++ (anchors1 ++ (clauses ++ extra))
  have hall_len : ∀ s ∈ all, l < s.length := by
    intro s hs
    have hl_eq : l = A + N := rfl
    simp only [all, List.mem_append] at hs
    rcases hs with hs | hs | hs | hs
    · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
      rw [length_anchorSeq]; nlinarith
    · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
      rw [length_anchorSeq]; nlinarith
    · rcases List.mem_map.mp hs with ⟨⟨C, j⟩, hCj, rfl⟩
      obtain ⟨_, hj, hCeq⟩ := List.mem_zipIdx hCj
      simp only [Nat.zero_add, Nat.sub_zero] at hj hCeq
      rw [length_clauseSeq (hC_le C (hCeq ▸ List.getElem_mem hj))]
      change l < (2 * cMax + 2) * (A + N)
      nlinarith
    · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
      rw [length_addedSeq]; nlinarith
  have hget_tag : ∀ (i : ℕ) (hi : i < all.length),
      all[i][l]'(hall_len _ (List.getElem_mem hi)) =
        if i < W then 10 + 2 * i
        else if i < 2 * W then 10 + 2 * (i - W) + 1
        else 10 + i := by
    intro i hi
    have hlen_all : all.length = 2 * W + m + k := by
      simp [all, hlen_a0, hlen_a1, hlen_cl, hlen_ex]; omega
    by_cases h1 : i < W
    · simp only [h1, ↓reduceIte]
      have hget : all[i] = anchorSeq 0 A N cMax (10 + 2 * i) := by
        simp only [all, List.getElem_append_left (by omega : i < anchors0.length),
          anchors0, List.getElem_map, List.getElem_range]
      simp only [hget]; exact anchorSeq_getElem_at_l hcMax_pos hl_pos
    · by_cases h2 : i < 2 * W
      · simp only [h1, h2, ↓reduceIte]
        have hstep1 : all[i] = (anchors1 ++ (clauses ++ extra))[i - W]'(by
            simp [hlen_a1, hlen_cl, hlen_ex]; omega) := by
          simp only [all, List.getElem_append_right (by omega : anchors0.length ≤ i), hlen_a0]
        have hget : all[i] = anchorSeq 1 A N cMax (10 + 2 * (i - W) + 1) := by
          rw [hstep1, List.getElem_append_left (by omega : i - W < anchors1.length)]
          simp [anchors1]
        simp only [hget]; exact anchorSeq_getElem_at_l hcMax_pos hl_pos
      · simp only [h1, h2, ↓reduceIte]
        have hstep1 : all[i] = (anchors1 ++ (clauses ++ extra))[i - W]'(by
            simp [hlen_a1, hlen_cl, hlen_ex]; omega) := by
          simp only [all, List.getElem_append_right (by omega : anchors0.length ≤ i), hlen_a0]
        have hstep2 : (anchors1 ++ (clauses ++ extra))[i - W]'(by
            simp [hlen_a1, hlen_cl, hlen_ex]; omega) =
            (clauses ++ extra)[i - W - W]'(by simp [hlen_cl, hlen_ex]; omega) := by
          rw [List.getElem_append_right (by omega : anchors1.length ≤ i - W)]
          simp only [hlen_a1]
        by_cases h3 : i < 2 * W + m
        · have hget : all[i] = clauseSeq vars A cMax (10 + i) (φ[i - 2 * W]'(by omega)) := by
            rw [hstep1, hstep2,
              List.getElem_append_left (by omega : i - W - W < clauses.length)]
            simp only [clauses, List.getElem_map, List.getElem_zipIdx]
            have hi_eq : i - W - W = i - 2 * W := by omega
            simp only [hi_eq]
            congr 1; omega
          simp only [hget]
          exact clauseSeq_getElem_at_l
            (hC_ne _ (List.getElem_mem _)) (hC_le _ (List.getElem_mem _)) hl_pos
        · have hget : all[i] = addedSeq A N cMax (10 + i) := by
            rw [hstep1, hstep2,
              List.getElem_append_right (by omega : clauses.length ≤ i - W - W)]
            simp only [hlen_cl, extra, List.getElem_map, List.getElem_range]
            congr 1; omega
          simp only [hget]; exact addedSeq_getElem_at_l hl_pos
  exact nodup_of_getElem_inj all l hall_len fun i j hi hj heq ↦ by
    rw [hget_tag i hi, hget_tag j hj] at heq
    split_ifs at heq <;> omega

/-- Every output of `satToReoptCSPKPlus k φ` satisfies all structural validity conditions of
`Reopt-CSP_{M_{k^+}}`, independent of whether `φ` is satisfiable. -/
theorem satToReoptCSPKPlus_valid (k : ℕ) (φ : CNF ℕ) :
    let q := (satToReoptCSPKPlus k φ).1
    q.orig.WellFormed ∧ q.orig.IsOptPat q.optPat ∧ q.extra.length = k ∧
      q.extra.Nodup ∧ (∀ s ∈ q.extra, s ∉ q.orig.seqs) ∧
      ∃ n, q.orig.patLen ≤ n ∧ (∀ s ∈ q.orig.seqs, s.length = n) ∧
        (∀ s ∈ q.extra, s.length = n) := by
  unfold satToReoptCSPKPlus
  by_cases hempty : φ.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    exact trivial_instance_valid k
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : φ.any List.isEmpty = true
    · simp only [hbad, ↓reduceIte]
      exact trivial_instance_valid k
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hφ_ne : φ ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty)
      have hC_ne : ∀ C ∈ φ, C ≠ [] := fun C hC hnil ↦
        hbad (List.any_eq_true.mpr ⟨C, hC, by simp [hnil]⟩)
      set vars := φ.distinctVars
      set N := vars.length
      set m := φ.length
      set cMax := φ.vars.length
      set W := m * N + k * N + 2
      set K := W * N + m * (N - 1) + k * N
      set A := 2 * K + 2
      set l := A + N
      set anchors0 := (List.range W).map fun idx ↦ anchorSeq 0 A N cMax (10 + 2 * idx)
      set anchors1 := (List.range W).map fun idx ↦ anchorSeq 1 A N cMax (10 + 2 * idx + 1)
      set clauses := φ.zipIdx.map fun p ↦ clauseSeq vars A cMax (10 + 2 * W + p.2) p.1
      set origSeqs := anchors0 ++ anchors1 ++ clauses
      set extra := (List.range k).map fun t ↦ addedSeq A N cMax (10 + 2 * W + m + t)
      have hC_le : ∀ C ∈ φ, C.length ≤ cMax := fun C hC ↦ by
        change C.length ≤ φ.vars.length
        rw [CNF.length_vars]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨C, hC, rfl⟩)
      have hcMax_pos : 1 ≤ cMax := by
        cases hφ : φ with
        | nil => exact absurd hφ hφ_ne
        | cons C0 _ =>
          have h1 := hC_le C0 (by rw [hφ]; exact List.mem_cons_self)
          have h2 : 1 ≤ C0.length :=
            List.length_pos_of_ne_nil (hC_ne C0 (by rw [hφ]; exact List.mem_cons_self))
          omega
      have hl_pos : 1 ≤ l := by omega
      have horig_len : ∀ s ∈ origSeqs, s.length = (2 * cMax + 2) * l := by
        intro s hs
        simp only [origSeqs, List.mem_append] at hs
        rcases hs with (hs | hs) | hs
        · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact length_anchorSeq 0 A N cMax _
        · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact length_anchorSeq 1 A N cMax _
        · rcases List.mem_map.mp hs with ⟨⟨C, j⟩, hCj, rfl⟩
          obtain ⟨_, hj, hCeq⟩ := List.mem_zipIdx hCj
          simp only [Nat.zero_add, Nat.sub_zero] at hj hCeq
          exact length_clauseSeq (hC_le C (hCeq ▸ List.getElem_mem hj))
      have hextra_len : ∀ s ∈ extra, s.length = (2 * cMax + 2) * l := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
        exact length_addedSeq A N cMax _
      have hall_nodup : (origSeqs ++ extra).Nodup :=
        main_seqs_nodup vars A cMax W k φ hcMax_pos hl_pos hC_ne hC_le
      have hcost0 : encodedPatternCost ⟨origSeqs, l⟩ (List.replicate l 9) = 0 := by
        rw [encodedPatternCost_eq_sum, List.sum_eq_zero_iff]
        intro x hx
        rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        simp only [origSeqs, List.mem_append] at hs
        rcases hs with (hs | hs) | hs
        · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact anchorSeq_cost_zero_pat9 0 A N cMax _
        · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact anchorSeq_cost_zero_pat9 1 A N cMax _
        · rcases List.mem_map.mp hs with ⟨⟨C, j⟩, hCj, rfl⟩
          obtain ⟨_, hj, hCeq⟩ := List.mem_zipIdx hCj
          simp only [Nat.zero_add, Nat.sub_zero] at hj hCeq
          exact clauseSeq_cost_zero_pat9 (hC_le C (hCeq ▸ List.getElem_mem hj))
      refine ⟨⟨fun hemp ↦ by
          dsimp only at hemp
          have hpos : 0 < origSeqs.length := by simp [origSeqs, anchors0, W]
          rw [hemp] at hpos
          exact absurd hpos (by decide),
        ⟨(2 * cMax + 2) * l, by nlinarith, horig_len⟩, (List.nodup_append.mp hall_nodup).1⟩,
        ⟨by simp, fun _ _ ↦ by omega⟩, by simp [extra], (List.nodup_append.mp hall_nodup).2.1,
        fun s hs hm ↦ (List.nodup_append.mp hall_nodup).2.2 s hm s hs rfl,
        ⟨(2 * cMax + 2) * l, by nlinarith, horig_len, hextra_len⟩⟩

/-! ### Main membership equivalence for `satToReoptCSPKPlus` -/

/-- Membership equivalence for `satToReoptCSPKPlus`: for every fixed `k ≥ 1`,
`satToReoptCSPKPlus k φ ∈ ReoptCSPKPlusDecision k ↔ φ ∈ SAT`. -/
theorem satToReoptCSPKPlus_mem_iff {k : ℕ} (hk : 1 ≤ k) (φ : CNF ℕ) :
    satToReoptCSPKPlus k φ ∈ ReoptCSPKPlusDecision k ↔ φ ∈ SAT := by
  have hval := satToReoptCSPKPlus_valid k φ
  unfold satToReoptCSPKPlus at hval ⊢
  by_cases hempty : φ.isEmpty = true
  · simp only [hempty, ↓reduceIte] at hval ⊢
    have hφ : φ = [] := List.isEmpty_iff.mp hempty
    have hsat : φ ∈ SAT := ⟨fun _ ↦ false, by simp [hφ]⟩
    refine ⟨fun _ ↦ hsat, fun _ ↦ ?_⟩
    refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2,
      [9], rfl, ?_⟩
    rw [encodedPatternCost_append]
    have hd0 : encodedPatternCost ⟨[[9]], 1⟩ [9] = 0 := by
      have hle := listBestAlignDist_le (l := 1) (s := [9]) (v := [9]) (p := 0) (Nat.succ_pos _)
      simp only [List.drop_zero] at hle
      have h0 : listHammingDist [9] ([9].take 1) = 0 := by decide
      rw [encodedPatternCost_eq_sum]
      simp [show listBestAlignDist 1 [9] [9] = 0 by omega]
    rw [hd0, zero_add, encodedPatternCost_eq_sum]
    have hle := list_sum_map_le_const ((List.range k).map fun t ↦ [10 + t])
      (fun s ↦ listBestAlignDist 1 s [9]) 1 (fun s _ ↦ by
        have h := listBestAlignDist_le (l := 1) (s := s) (v := [9]) (p := 0) (Nat.succ_pos _)
        have hlen := listHammingDist_le_left [9] ((s.drop 0).take 1)
        simp only [List.length_singleton] at hlen
        omega)
    simpa using hle
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    by_cases hbad : φ.any List.isEmpty = true
    · simp only [hbad, ↓reduceIte] at hval ⊢
      have hunsat : φ ∉ SAT := by
        rintro ⟨σ, hσ⟩
        rcases List.any_eq_true.mp hbad with ⟨C, hC, hCe⟩
        have hCnil : C = [] := List.isEmpty_iff.mp hCe
        have hCtrue := (CNF.eval_eq_true_iff σ φ).mp hσ C hC
        simp [hCnil] at hCtrue
      refine ⟨fun hmem ↦ ?_, fun hsat ↦ absurd hsat hunsat⟩
      rcases hmem with ⟨_, _, _, _, _, _, v', hvlen, hcost⟩
      dsimp only at hvlen hcost
      cases v' with
      | nil => simp at hvlen
      | cons c tail =>
        cases tail with
        | cons _ _ => simp at hvlen
        | nil =>
          have h0_mem : [10] ∈ (List.range k).map fun t ↦ [10 + t] :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
          rw [encodedPatternCost_append, encodedPatternCost_cons, encodedPatternCost_nil,
            add_zero] at hcost
          have hd10_le : listBestAlignDist 1 [10] [c] ≤
              encodedPatternCost ⟨(List.range k).map fun t ↦ [10 + t], 1⟩ [c] :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨[10], h0_mem, rfl⟩)
          obtain ⟨p1, hp1, heq1⟩ := exists_listBestAlignDist (l := 1) (s := [9]) (v := [c]) rfl
          obtain ⟨p2, hp2, heq2⟩ := exists_listBestAlignDist (l := 1) (s := [10]) (v := [c]) rfl
          have hp10 : p1 = 0 := by simp at hp1; omega
          have hp20 : p2 = 0 := by simp at hp2; omega
          rw [hp10] at heq1; rw [hp20] at heq2
          have hd9 : listHammingDist [c] (([9].drop 0).take 1) = if c ≠ 9 then 1 else 0 := by
            simp [listHammingDist_cons, listHammingDist_nil_left]
          have hd10 : listHammingDist [c] (([10].drop 0).take 1) = if c ≠ 10 then 1 else 0 := by
            simp [listHammingDist_cons, listHammingDist_nil_left]
          rw [hd9] at heq1; rw [hd10] at heq2
          by_cases hc9 : c = 9
          · subst hc9; simp at heq1 heq2; omega
          · simp [hc9] at heq1; omega
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      have hφ_ne : φ ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty)
      have hC_ne : ∀ C ∈ φ, C ≠ [] := fun C hC hnil ↦
        hbad (List.any_eq_true.mpr ⟨C, hC, by simp [hnil]⟩)
      set vars := φ.distinctVars
      set N := vars.length
      set m := φ.length
      set cMax := φ.vars.length
      set W := m * N + k * N + 2
      set K := W * N + m * (N - 1) + k * N
      set A := 2 * K + 2
      set l := A + N
      set anchors0 := (List.range W).map fun idx ↦ anchorSeq 0 A N cMax (10 + 2 * idx)
      set anchors1 := (List.range W).map fun idx ↦ anchorSeq 1 A N cMax (10 + 2 * idx + 1)
      set clauses := φ.zipIdx.map fun p ↦ clauseSeq vars A cMax (10 + 2 * W + p.2) p.1
      set origSeqs := anchors0 ++ anchors1 ++ clauses
      set extra := (List.range k).map fun t ↦ addedSeq A N cMax (10 + 2 * W + m + t)
      have hnd_vars : vars.Nodup := CNF.nodup_distinctVars φ
      have hC_le_cMax : ∀ C ∈ φ, C.length ≤ cMax := fun C hC ↦ by
        change C.length ≤ φ.vars.length
        rw [CNF.length_vars]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨C, hC, rfl⟩)
      have hN_pos : 1 ≤ N := by
        cases hφ : φ with
        | nil => exact absurd hφ hφ_ne
        | cons C0 _ =>
          have hC0ne := hC_ne C0 (by rw [hφ]; exact List.mem_cons_self)
          cases hC0 : C0 with
          | nil => exact absurd hC0 hC0ne
          | cons lit _ =>
            have hmem : lit.1 ∈ vars := by
              rw [CNF.mem_distinctVars, CNF.mem_vars]
              exact ⟨C0, by rw [hφ]; exact List.mem_cons_self, lit.2,
                by rw [hC0]; exact List.mem_cons_self⟩
            exact List.length_pos_of_mem hmem
      have hcMax_pos : 1 ≤ cMax := by
        cases hφ : φ with
        | nil => exact absurd hφ hφ_ne
        | cons C0 _ =>
          have h1 := hC_le_cMax C0 (by rw [hφ]; exact List.mem_cons_self)
          have h2 : 1 ≤ C0.length :=
            List.length_pos_of_ne_nil (hC_ne C0 (by rw [hφ]; exact List.mem_cons_self))
          omega
      constructor
      · -- Soundness (`ReoptCSPKPlusDecision k → SAT`).
        rintro ⟨_, _, _, _, _, _, v, hvlen, hcost⟩
        have hcost_split :
            encodedPatternCost ⟨anchors0, l⟩ v +
            encodedPatternCost ⟨anchors1, l⟩ v +
            encodedPatternCost ⟨clauses, l⟩ v +
            encodedPatternCost ⟨extra, l⟩ v ≤ K := by
          simpa [origSeqs, encodedPatternCost_append, Nat.add_assoc] using hcost
        have hsNew0_mem : addedSeq A N cMax (10 + 2 * W + m) ∈ extra :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
        have hsNew0_cost : listBestAlignDist l (addedSeq A N cMax (10 + 2 * W + m)) v ≤ K := by
          have h1 : listBestAlignDist l (addedSeq A N cMax (10 + 2 * W + m)) v ≤
              encodedPatternCost ⟨extra, l⟩ v :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨_, hsNew0_mem, rfl⟩)
          omega
        have hforb_all := addedSeq_count_forbidden_le hvlen hsNew0_cost
        have hforb_sep : ∀ r < 2 * W, v.count 9 + v.count (10 + r) ≤ K := by
          intro r hr
          have hle := sum_count_nodup_le_countP v
            (fun a ↦ decide (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 10 + 2 * W + m))
            (xs := [9, 10 + r]) (by simp; omega) (fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> simp <;> omega)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle
          omega
        set c2 := min (v.count 2) A
        set nRest := v.countP (fun a ↦ decide (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2))
        have hpart := list_count_partition v
        have hpair_ge : ∀ idx < W,
            N + (A - c2) + (v.count 2 - c2) + nRest ≤
              listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v +
              listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v +
              (v.count (10 + 2 * idx) + v.count (10 + 2 * idx + 1)) := by
          intro idx hidx
          have hmem0 : anchorSeq 0 A N cMax (10 + 2 * idx) ∈ anchors0 :=
            List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
          have hmem1 : anchorSeq 1 A N cMax (10 + 2 * idx + 1) ∈ anchors1 :=
            List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
          have hc0_le : listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v ≤ K := by
            have := List.le_sum_of_mem
              (List.mem_map.mpr ⟨_, hmem0, rfl⟩ :
                listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v ∈
                  anchors0.map fun s ↦ listBestAlignDist l s v)
            simp only [encodedPatternCost_eq_sum] at hcost_split
            omega
          have hc1_le : listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v ≤ K := by
            have := List.le_sum_of_mem
              (List.mem_map.mpr ⟨_, hmem1, rfl⟩ :
                listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v ∈
                  anchors1.map fun s ↦ listBestAlignDist l s v)
            simp only [encodedPatternCost_eq_sum] at hcost_split
            omega
          have hd0 := anchorSeq_dist_ge (Or.inl rfl) hcMax_pos (by omega) rfl hvlen
            (hforb_sep (2 * idx) (by omega)) hc0_le
          have hd1 := anchorSeq_dist_ge (Or.inr rfl) hcMax_pos (by omega) rfl hvlen
            (hforb_sep (2 * idx + 1) (by omega)) (by rw [← Nat.add_assoc]; exact hc1_le)
          rw [← Nat.add_assoc] at hd1
          change A + N - c2 - v.count 0 - v.count (10 + 2 * idx) ≤
            listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v at hd0
          change A + N - c2 - v.count 1 - v.count (10 + 2 * idx + 1) ≤
            listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v at hd1
          have hvlen' : v.length = A + N := hvlen
          have hc2_leA : c2 ≤ A := Nat.min_le_right _ _
          have hc2_lev : c2 ≤ v.count 2 := Nat.min_le_left _ _
          omega
        have hsum_seps :
            ((List.range W).map fun idx ↦
              v.count (10 + 2 * idx) + v.count (10 + 2 * idx + 1)).sum ≤ nRest := by
          have hflat : ∀ w : ℕ, ((List.range (2 * w)).map fun r ↦ v.count (10 + r)).sum =
              ((List.range w).map fun idx ↦
                v.count (10 + 2 * idx) + v.count (10 + 2 * idx + 1)).sum := by
            intro w
            induction w with
            | zero => simp
            | succ w ih =>
              rw [show 2 * (w + 1) = (2 * w + 1) + 1 by omega,
                List.range_succ, List.range_succ, List.range_succ,
                List.map_append, List.map_append, List.map_append,
                List.sum_append, List.sum_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                ← Nat.add_assoc]
              omega
          rw [← hflat W]
          have hmap : ((List.range (2 * W)).map fun r ↦ v.count (10 + r)) =
              (((List.range (2 * W)).map fun r ↦ 10 + r).map fun x ↦ v.count x) := by
            rw [List.map_map]; rfl
          rw [hmap]
          refine sum_count_nodup_le_countP v (fun a ↦ decide (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2)) ?_ ?_
          · rw [List.nodup_map_iff_inj_on List.nodup_range]; intro a _ b _ h; omega
          · intro x hx
            rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
            simp; omega
        have hsum_anchors :
            W * (N + (A - c2) + (v.count 2 - c2) + nRest) ≤
              encodedPatternCost ⟨anchors0, l⟩ v + encodedPatternCost ⟨anchors1, l⟩ v + nRest := by
          have h0 : encodedPatternCost ⟨anchors0, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors0]; rw [List.map_map]; rfl
          have h1 : encodedPatternCost ⟨anchors1, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors1]; rw [List.map_map]; rfl
          have hadd_sum : ∀ xs : List ℕ, ∀ f g h : ℕ → ℕ,
              (xs.map fun i ↦ f i + g i + h i).sum =
                (xs.map f).sum + (xs.map g).sum + (xs.map h).sum := by
            intro xs f g h
            induction xs with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
          have hge_all := list_sum_map_ge_const (List.range W)
            (fun idx ↦ listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v +
              listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v +
              (v.count (10 + 2 * idx) + v.count (10 + 2 * idx + 1)))
            (N + (A - c2) + (v.count 2 - c2) + nRest)
            (fun idx hidx ↦ hpair_ge idx (List.mem_range.mp hidx))
          rw [List.length_range, hadd_sum] at hge_all
          omega
        have hW_big : m * (N - 1) + k * N < W - 1 := by
          have : m * (N - 1) ≤ m * N := Nat.mul_le_mul_left m (Nat.sub_le N 1)
          omega
        have hnRest0 : nRest = 0 := by
          by_contra hne
          have hpos : 1 ≤ nRest := Nat.pos_of_ne_zero hne
          have h1 : W * N + W * nRest ≤ W * (N + (A - c2) + (v.count 2 - c2) + nRest) := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left W (by omega)
          have hsplitW : (W - 1) * nRest + nRest = W * nRest := by
            have hWpos : 1 ≤ W := by omega
            have : W = (W - 1) + 1 := by omega
            conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
          have h2 : W - 1 ≤ (W - 1) * nRest := Nat.le_mul_of_pos_right _ hpos
          omega
        have hcnt2_eq : v.count 2 = A := by
          have hdiff0 : (A - c2) + (v.count 2 - c2) = 0 := by
            by_contra hne
            have hpos : 1 ≤ (A - c2) + (v.count 2 - c2) := Nat.pos_of_ne_zero hne
            have h1 : W * N + W ≤ W * (N + (A - c2) + (v.count 2 - c2) + nRest) := by
              calc W * N + W = W * (N + 1) := by ring
                _ ≤ W * (N + (A - c2) + (v.count 2 - c2) + nRest) :=
                    Nat.mul_le_mul_left W (by omega)
            omega
          have hc2_leA : c2 ≤ A := Nat.min_le_right _ _
          have hc2_lev : c2 ≤ v.count 2 := Nat.min_le_left _ _
          omega
        have hv_only : ∀ a ∈ v, a = 0 ∨ a = 1 ∨ a = 2 := by
          intro a ha
          by_contra hnot
          push Not at hnot
          have hpos : 0 < nRest := by
            rw [List.countP_pos_iff]
            exact ⟨a, ha, decide_eq_true ⟨hnot.1, hnot.2.1, hnot.2.2⟩⟩
          omega
        have hvlen_AN : v.length = A + N := hvlen
        have hcnt01 : v.count 0 + v.count 1 = N := by omega
        have hv_head : ∀ i (hi : i < A),
            v[i]'(hvlen_AN ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right A N)) = 2 := by
          by_contra hnot
          push Not at hnot
          obtain ⟨i, hiA, hvi⟩ := hnot
          have hpair_mis : ∀ idx < W,
              N + 2 ≤ listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v +
                listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v := by
            intro idx hidx
            have hmem0 : anchorSeq 0 A N cMax (10 + 2 * idx) ∈ anchors0 :=
              List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
            have hmem1 : anchorSeq 1 A N cMax (10 + 2 * idx + 1) ∈ anchors1 :=
              List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
            have hc0_le : listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v ≤ K := by
              have := List.le_sum_of_mem
                (List.mem_map.mpr ⟨_, hmem0, rfl⟩ :
                  listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v ∈
                    anchors0.map fun s ↦ listBestAlignDist l s v)
              simp only [encodedPatternCost_eq_sum] at hcost_split
              omega
            have hc1_le : listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v ≤ K := by
              have := List.le_sum_of_mem
                (List.mem_map.mpr ⟨_, hmem1, rfl⟩ :
                  listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v ∈
                    anchors1.map fun s ↦ listBestAlignDist l s v)
              simp only [encodedPatternCost_eq_sum] at hcost_split
              omega
            have hd0 := anchorSeq_dist_ge_of_misplaced_two (Or.inl rfl) hcMax_pos (by omega)
              rfl hvlen hv_only ⟨i, hiA, hvi⟩ hc0_le
            have hd1 := anchorSeq_dist_ge_of_misplaced_two (Or.inr rfl) hcMax_pos (by omega)
              rfl hvlen hv_only ⟨i, hiA, hvi⟩ hc1_le
            change N + 1 - v.count 0 ≤
              listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v at hd0
            change N + 1 - v.count 1 ≤
              listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v at hd1
            omega
          have h0 : encodedPatternCost ⟨anchors0, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors0]; rw [List.map_map]; rfl
          have h1 : encodedPatternCost ⟨anchors1, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors1]; rw [List.map_map]; rfl
          have hadd2 : ∀ xs : List ℕ, ∀ f g : ℕ → ℕ,
              (xs.map fun j ↦ f j + g j).sum = (xs.map f).sum + (xs.map g).sum := by
            intro xs f g
            induction xs with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
          have hge_mis := list_sum_map_ge_const (List.range W)
            (fun idx ↦ listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v +
              listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v)
            (N + 2) (fun idx hidx ↦ hpair_mis idx (List.mem_range.mp hidx))
          rw [List.length_range, hadd2] at hge_mis
          have hW2 : W * N + W ≤ W * (N + 2) := by nlinarith
          omega
        set v_var := v.drop A
        have hv_split : v = List.replicate A 2 ++ v_var := by
          have htake : v.take A = List.replicate A 2 := by
            apply List.ext_getElem (by rw [List.length_take, List.length_replicate]; omega)
            intro i hi _
            simp only [List.getElem_take, List.getElem_replicate]
            exact hv_head i (by simp at hi; omega)
          rw [← htake, List.take_append_drop]
        have hv_var_len : v_var.length = N := by rw [List.length_drop, hvlen]; omega
        have hv_var_bits : ∀ b ∈ v_var, b = 0 ∨ b = 1 := by
          intro b hb
          rcases hv_only b (List.mem_of_mem_drop hb) with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have hc := congrArg (List.count 2) hv_split
            rw [List.count_append, List.count_replicate_self, hcnt2_eq] at hc
            exact absurd hb (List.count_eq_zero.mp (by omega))
        have hanchors_ge : W * N ≤
            encodedPatternCost ⟨anchors0, l⟩ v + encodedPatternCost ⟨anchors1, l⟩ v := by
          have : W * N ≤ W * (N + (A - c2) + (v.count 2 - c2) + nRest) :=
            Nat.mul_le_mul_left W (by omega)
          omega
        have hextra_ge : k * N ≤ encodedPatternCost ⟨extra, l⟩ v := by
          rw [encodedPatternCost_eq_sum]
          have hge_each : ∀ s ∈ extra, N ≤ listBestAlignDist l s v := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
            obtain ⟨p, hp, hdist⟩ := exists_listBestAlignDist (l := l)
              (s := addedSeq A N cMax (10 + 2 * W + m + t)) hvlen
            have hy_len :
                (((addedSeq A N cMax (10 + 2 * W + m + t)).drop p).take l).length = l := by
              rw [List.length_take, List.length_drop, length_addedSeq]
              rw [length_addedSeq] at hp
              have heq : (2 * cMax + 2) * (A + N) = (2 * cMax + 1) * (A + N) + l := by
                change (2 * cMax + 2) * (A + N) = (2 * cMax + 1) * (A + N) + (A + N); ring
              rw [heq] at hp ⊢
              omega
            have hge := listHammingDist_ge_of_disjoint_pred hvlen hy_len
              (fun a ↦ decide (a = 0 ∨ a = 1)) (fun a ha ↦ by
                have hmem : a ∈ addedSeq A N cMax (10 + 2 * W + m + t) :=
                  List.mem_of_mem_drop (List.mem_of_mem_take ha)
                rcases addedSeq_symbols hmem with rfl | rfl | rfl
                · simp
                · simp
                · simp; omega)
            have hcntP : v.countP (fun a ↦ decide (a = 0 ∨ a = 1)) = N := by
              rw [hv_split, List.countP_append]
              have hleft : (List.replicate A 2).countP (fun a ↦ decide (a = 0 ∨ a = 1)) = 0 := by
                rw [List.countP_eq_zero]
                intro x hx; rw [(List.mem_replicate.mp hx).2]; simp
              have hright : v_var.countP (fun a ↦ decide (a = 0 ∨ a = 1)) = v_var.length := by
                rw [List.countP_eq_length]
                intro b hb; rcases hv_var_bits b hb with rfl | rfl <;> simp
              omega
            omega
          have hsum := list_sum_map_ge_const extra (fun s ↦ listBestAlignDist l s v) N hge_each
          simpa [extra] using hsum
        have hclauses_le : encodedPatternCost ⟨clauses, l⟩ v ≤ m * (N - 1) := by omega
        have hclauses_each_ge : ∀ s ∈ clauses, N - 1 ≤ listBestAlignDist l s v := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨⟨C, j⟩, hCj, rfl⟩
          obtain ⟨_, hj_lt, hCeq⟩ := List.mem_zipIdx hCj
          simp only [Nat.zero_add, Nat.sub_zero] at hj_lt hCeq
          have hCmem : C ∈ φ := hCeq ▸ List.getElem_mem hj_lt
          rw [hv_split]
          exact (clauseSeq_cost_ge_and_sat hnd_vars (by omega) (by omega)
            (hC_le_cMax C hCmem) hv_var_len hv_var_bits).1
        have hclauses_eq : ∀ s ∈ clauses, listBestAlignDist l s v = N - 1 := by
          have hlen_cl : clauses.length = m := by simp [clauses, m]
          exact list_sum_map_eq_all clauses (fun s ↦ listBestAlignDist l s v) (N - 1)
            hclauses_each_ge (by
              rw [encodedPatternCost_eq_sum] at hclauses_le
              simpa [hlen_cl] using hclauses_le)
        refine ⟨fun x ↦ decide (v_var.getD (vars.idxOf x) 0 = 1), ?_⟩
        rw [CNF.eval_eq_true_iff]
        intro C hC
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hC
        have hCj_mem : (C, j) ∈ φ.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [hj_lt, hj_eq]
        have hs_mem : clauseSeq vars A cMax (10 + 2 * W + j) C ∈ clauses :=
          List.mem_map.mpr ⟨(C, j), hCj_mem, rfl⟩
        have hs_cost := hclauses_eq _ hs_mem
        rw [hv_split] at hs_cost
        obtain ⟨lit, hlitC, idx, hidx, hvar_eq, hbit_eq⟩ :=
          (clauseSeq_cost_ge_and_sat (A := A) (cMax := cMax) (sep := 10 + 2 * W + j)
            hnd_vars (by omega) (by omega)
            (hC_le_cMax C hC) hv_var_len hv_var_bits).2 (by
              have hsc : listBestAlignDist (A + N)
                  (clauseSeq vars A cMax (10 + 2 * W + j) C) (List.replicate A 2 ++ v_var) =
                  N - 1 := hs_cost
              change listBestAlignDist (A + N)
                (clauseSeq vars A cMax (10 + 2 * W + j) C) (List.replicate A 2 ++ v_var) < N
              omega)
        rw [Clause.eval_eq_true_iff]
        refine ⟨lit, hlitC, ?_⟩
        have hidxOf : vars.idxOf lit.1 = idx := by
          rw [← hvar_eq]
          exact List.Nodup.idxOf_getElem hnd_vars idx hidx
        have hgetD : v_var.getD idx 0 = v_var[idx]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hidxOf, hgetD, hbit_eq]
        cases lit.2 <;> simp
      · -- Completeness (`SAT → ReoptCSPKPlusDecision k`).
        rintro ⟨σ, hσ⟩
        refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2, ?_⟩
        set v := List.replicate A 2 ++ vars.map fun x ↦ if σ x then 1 else 0
        refine ⟨v, by simp [v, l, N], ?_⟩
        simp only [origSeqs, encodedPatternCost_append]
        have hanchors_le :
            encodedPatternCost ⟨anchors0, l⟩ v + encodedPatternCost ⟨anchors1, l⟩ v ≤ W * N := by
          have h0 : encodedPatternCost ⟨anchors0, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors0]; rw [List.map_map]; rfl
          have h1 : encodedPatternCost ⟨anchors1, l⟩ v =
              ((List.range W).map fun idx ↦
                listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v).sum := by
            rw [encodedPatternCost_eq_sum]; dsimp only [anchors1]; rw [List.map_map]; rfl
          have hadd2 : ∀ xs : List ℕ, ∀ f g : ℕ → ℕ,
              (xs.map fun j ↦ f j + g j).sum = (xs.map f).sum + (xs.map g).sum := by
            intro xs f g
            induction xs with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
          rw [h0, h1, ← hadd2]
          have hle := list_sum_map_le_const (List.range W)
            (fun idx ↦ listBestAlignDist l (anchorSeq 0 A N cMax (10 + 2 * idx)) v +
              listBestAlignDist l (anchorSeq 1 A N cMax (10 + 2 * idx + 1)) v)
            N (fun idx _ ↦ by
              have hd0 := listBestAlignDist_le (l := l) (s := anchorSeq 0 A N cMax (10 + 2 * idx))
                (v := v) (p := 0) (Nat.succ_pos _)
              have hd1 := listBestAlignDist_le (l := l)
                (s := anchorSeq 1 A N cMax (10 + 2 * idx + 1)) (v := v) (p := 0) (Nat.succ_pos _)
              have ht0 : ((anchorSeq 0 A N cMax (10 + 2 * idx)).drop 0).take l =
                  List.replicate A 2 ++ List.replicate N 0 :=
                take_anchorSeq 0 A N cMax (10 + 2 * idx)
              have ht1 : ((anchorSeq 1 A N cMax (10 + 2 * idx + 1)).drop 0).take l =
                  List.replicate A 2 ++ List.replicate N 1 :=
                take_anchorSeq 1 A N cMax (10 + 2 * idx + 1)
              rw [ht0] at hd0; rw [ht1] at hd1
              have hsum := listHammingDist_assign_anchor vars σ A
              change listHammingDist v (List.replicate A 2 ++ List.replicate N 0) +
                listHammingDist v (List.replicate A 2 ++ List.replicate N 1) = N at hsum
              omega)
          simpa using hle
        have hclauses_le : encodedPatternCost ⟨clauses, l⟩ v ≤ m * (N - 1) := by
          rw [encodedPatternCost_eq_sum]
          have hle := list_sum_map_le_const clauses (fun s ↦ listBestAlignDist l s v) (N - 1)
            (fun s hs ↦ by
              rcases List.mem_map.mp hs with ⟨⟨C, j⟩, hCj, rfl⟩
              obtain ⟨_, hj_lt, hCeq⟩ := List.mem_zipIdx hCj
              simp only [Nat.zero_add, Nat.sub_zero] at hj_lt hCeq
              have hCmem : C ∈ φ := hCeq ▸ List.getElem_mem hj_lt
              exact listBestAlignDist_clauseSeq_of_sat σ (hC_le_cMax C hCmem)
                (fun lit hlit ↦ by
                  rw [CNF.mem_distinctVars, CNF.mem_vars]
                  exact ⟨C, hCmem, lit.2, hlit⟩)
                ((CNF.eval_eq_true_iff σ φ).mp hσ C hCmem))
          simpa [clauses, m] using hle
        have hextra_le : encodedPatternCost ⟨extra, l⟩ v ≤ k * N := by
          rw [encodedPatternCost_eq_sum]
          have hle := list_sum_map_le_const extra (fun s ↦ listBestAlignDist l s v) N
            (fun s hs ↦ by
              rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
              exact listBestAlignDist_addedSeq_assign vars σ A cMax _)
          simpa [extra] using hle
        omega

/-! ### Polynomial-time computability of `satToReoptCSPKPlus` -/

private def redW (k : ℕ) (φ : CNF ℕ) : ℕ :=
  φ.length * φ.distinctVars.length + k * φ.distinctVars.length + 2

private def redK (k : ℕ) (φ : CNF ℕ) : ℕ :=
  redW k φ * φ.distinctVars.length + φ.length * (φ.distinctVars.length - 1) +
    k * φ.distinctVars.length

private def redA (k : ℕ) (φ : CNF ℕ) : ℕ := 2 * redK k φ + 2

private theorem computableInPolyTime_redW (k : ℕ) :
    ComputableInPolyTime (redW k) encCNF encUnary := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hm hN)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hN))
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_redK (k : ℕ) :
    ComputableInPolyTime (redK k) encCNF encUnary := by
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_redW k) hN)
      (ComputableInPolyTime.unary_mul' hm
        (ComputableInPolyTime.unary_sub' hN (ComputableInPolyTime.const 1))))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hN)

private theorem computableInPolyTime_redA (k : ℕ) :
    ComputableInPolyTime (redA k) encCNF encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) (computableInPolyTime_redK k))
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_ha0Step :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ anchorSeq 0 q.1.1.1 q.1.1.2 q.1.2 (10 + 2 * q.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encNat) := by
  have hq1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hidx := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hsep := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 10)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx))
  exact (computableInPolyTime_anchorSeq 0).comp (hq1.prod hsep)

private theorem computableInPolyTime_ha1Step :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ anchorSeq 1 q.1.1.1 q.1.1.2 q.1.2 (10 + 2 * q.2 + 1))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encNat) := by
  have hq1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hidx := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hsep := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 10)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx))
      (ComputableInPolyTime.const 1))
  exact (computableInPolyTime_anchorSeq 1).comp (hq1.prod hsep)

private theorem computableInPolyTime_hclStep :
    ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × ℕ) × ℕ) × (Clause ℕ × ℕ) ↦
        clauseSeq q.1.1.1.1 q.1.1.1.2 q.1.1.2 (10 + 2 * q.1.2 + q.2.2) q.2.1)
      (encPair (encPair (encPair (encPair (encList encNat) encUnary) encUnary) encUnary)
        (encPair (encList (encPair encNat encBool)) encUnary))
      (encList encNat) := by
  let encLP := encPair (encPair (encPair (encList encNat) encUnary) encUnary) encUnary
  let encRP := encPair (encList (encPair encNat encBool)) encUnary
  have hq1 := ComputableInPolyTime.fst encLP encRP
  have hq2 := ComputableInPolyTime.snd encLP encRP
  have hqpar := ComputableInPolyTime.fst' hq1
  have hqW := ComputableInPolyTime.snd' hq1
  have hqC := ComputableInPolyTime.fst' hq2
  have hqj := ComputableInPolyTime.snd' hq2
  have hsep := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 10)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hqW))
      hqj)
  exact (computableInPolyTime_clauseSeq.comp (hqpar.prod (hqC.prod hsep))).of_enc_eq
    fun _ ↦ congrArg (encList encNat) rfl

private theorem computableInPolyTime_hexStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ ↦
        addedSeq q.1.1.1.1 q.1.1.1.2 q.1.1.2 (10 + 2 * q.1.2.1 + q.1.2.2 + q.2))
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary))
        encUnary)
      (encList encNat) := by
  let encEP := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary)
  have hq1 := ComputableInPolyTime.fst encEP encUnary
  have ht := ComputableInPolyTime.snd encEP encUnary
  have hqANc := ComputableInPolyTime.fst' hq1
  have hqWm := ComputableInPolyTime.snd' hq1
  have hqW := ComputableInPolyTime.fst' hqWm
  have hqm := ComputableInPolyTime.snd' hqWm
  have hsep := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 10)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hqW))
        hqm)
      ht)
  exact computableInPolyTime_addedSeq.comp (hqANc.prod hsep)

theorem computableInPolyTime_satToReoptCSPKPlus (k : ℕ) :
    ComputableInPolyTime (satToReoptCSPKPlus k) encCNF
      (encPair encEncodedReoptKPlus encNat) := by
  let encOut := encPair encEncodedReoptKPlus encNat
  have hempty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))
  have hanyEmpty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    ComputableInPolyTime.anyWith
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encUnit (encList (encPair encNat encBool))))
      (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have hyes : ComputableInPolyTime
      (fun _ : CNF ℕ ↦
        ((⟨⟨[[9]], 1⟩, [9], (List.range k).map fun t ↦ [10 + t]⟩ : EncodedReoptKPlus), k))
      encCNF encOut :=
    ComputableInPolyTime.const _
  have hno : ComputableInPolyTime
      (fun _ : CNF ℕ ↦
        ((⟨⟨[[9]], 1⟩, [9], (List.range k).map fun t ↦ [10 + t]⟩ : EncodedReoptKPlus), 0))
      encCNF encOut :=
    ComputableInPolyTime.const _
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hcMax : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.length) encCNF encUnary :=
    SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hW : ComputableInPolyTime (redW k) encCNF encUnary := computableInPolyTime_redW k
  have hK : ComputableInPolyTime (redK k) encCNF encUnary := computableInPolyTime_redK k
  have hA : ComputableInPolyTime (redA k) encCNF encUnary := computableInPolyTime_redA k
  have hl := ComputableInPolyTime.unary_add' hA hN
  have hparANc := (hA.prod hN).prod hcMax
  have hrngW := ComputableInPolyTime.range.comp hW
  have hanchors0 := ComputableInPolyTime.mapWith computableInPolyTime_ha0Step hparANc hrngW
  have hanchors1 := ComputableInPolyTime.mapWith computableInPolyTime_ha1Step hparANc hrngW
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx) encCNF
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
    ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
  have hclPar := ((hvars.prod hA).prod hcMax).prod hW
  have hclauses := ComputableInPolyTime.mapWith computableInPolyTime_hclStep hclPar hzip
  have horigSeqs := (ComputableInPolyTime.listAppend (encList encNat)).comp
    (((ComputableInPolyTime.listAppend (encList encNat)).comp (hanchors0.prod hanchors1)).prod
      hclauses)
  have horig := encEncodedCSPInstance_mk_polyTime horigSeqs hl
  have hoptPat := ComputableInPolyTime.replicate (encA := encNat) hl (ComputableInPolyTime.const 9)
  have hexPar := hparANc.prod (hW.prod hm)
  have hextra := ComputableInPolyTime.mapWith computableInPolyTime_hexStep hexPar
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range k))
  have hmain := (encEncodedReoptKPlus_mk_polyTime horig hoptPat hextra).prod
    (ComputableInPolyTime.unary_to_binary.comp hK)
  have hinner := ComputableInPolyTime.ite' (encC := encBool) hanyEmpty hno hmain
  have houter := ComputableInPolyTime.ite' (encC := encBool) hempty hyes hinner
  refine houter.of_enc_eq fun φ ↦ congrArg encOut ?_
  unfold satToReoptCSPKPlus redA redK redW
  by_cases h1 : φ.isEmpty = true
  · simp [h1]
  · by_cases h2 : φ.any List.isEmpty = true
    · simp [h1, h2]
    · simp [h1, h2]

/-! ### NP-hardness theorems (**Theorem 2**, `thm:hard`, `main.tex:247–258`, and `main.tex:343`) -/

/-- `SAT ≤_P Reopt-CSP_{M_{k^+}}` for every fixed `k ≥ 1`. -/
theorem polyTimeReducible_SAT_reoptCSPKPlus {k : ℕ} (hk : 1 ≤ k) :
    PolyTimeReducible encCNF (encPair encEncodedReoptKPlus encNat) SAT
      (ReoptCSPKPlusDecision k) :=
  ⟨satToReoptCSPKPlus k, computableInPolyTime_satToReoptCSPKPlus k, fun φ ↦
    (satToReoptCSPKPlus_mem_iff hk φ).symm⟩

/-- `Reopt-CSP_{M_{k^+}}` is NP-hard for every fixed `k ≥ 1` (`main.tex:343`). -/
theorem reoptCSPKPlusDecision_npHard {k : ℕ} (hk : 1 ≤ k) :
    NPHard (encPair encEncodedReoptKPlus encNat) (ReoptCSPKPlusDecision k) :=
  CookLevin.SAT_npHard.trans (polyTimeReducible_SAT_reoptCSPKPlus hk)

/-- Membership equivalence for the `k = 1` specialization `satToReoptCSPPlus`. -/
theorem satToReoptCSPPlus_mem_iff (φ : CNF ℕ) :
    satToReoptCSPPlus φ ∈ ReoptCSPPlusDecision ↔ φ ∈ SAT := by
  rw [← satToReoptCSPKPlus_mem_iff (k := 1) le_rfl φ]
  have hex_len : (satToReoptCSPKPlus 1 φ).1.extra.length = 1 :=
    (satToReoptCSPKPlus_valid 1 φ).2.2.1
  obtain ⟨sNew, hsNew⟩ := List.length_eq_one_iff.mp hex_len
  rw [mem_reoptCSPPlusDecision_iff, mem_reoptCSPKPlusDecision_iff]
  unfold satToReoptCSPPlus
  simp only [hsNew, List.headD_cons, List.length_singleton,
    List.nodup_singleton, List.mem_singleton, forall_eq, true_and]

theorem computableInPolyTime_satToReoptCSPPlus :
    ComputableInPolyTime satToReoptCSPPlus encCNF (encPair encEncodedReoptPlus encNat) := by
  have hk1 := computableInPolyTime_satToReoptCSPKPlus 1
  have h1 := ComputableInPolyTime.fst' hk1
  have h2 := ComputableInPolyTime.snd' hk1
  have horig := encEncodedReoptKPlus_orig_polyTime h1
  have hopt := encEncodedReoptKPlus_optPat_polyTime h1
  have hex := encEncodedReoptKPlus_extra_polyTime h1
  have hnew := (ComputableInPolyTime.headD (encA := encList encNat) []).comp hex
  exact (encEncodedReoptPlus_mk_polyTime horig hopt hnew).prod h2

/-- `SAT ≤_P Reopt-CSP_{M_+}`. -/
theorem polyTimeReducible_SAT_reoptCSPPlus :
    PolyTimeReducible encCNF (encPair encEncodedReoptPlus encNat) SAT ReoptCSPPlusDecision :=
  ⟨satToReoptCSPPlus, computableInPolyTime_satToReoptCSPPlus, fun φ ↦
    (satToReoptCSPPlus_mem_iff φ).symm⟩

/-- **Theorem 2 (`thm:hard`, `main.tex:247`)**: `Reopt-CSP_{M_+}` is NP-hard under
polynomial-time many-one reductions. -/
theorem reoptCSPPlusDecision_npHard :
    NPHard (encPair encEncodedReoptPlus encNat) ReoptCSPPlusDecision :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_reoptCSPPlus

/-- Membership equivalence for `satToCSP`. -/
theorem satToCSP_mem_iff (φ : CNF ℕ) :
    satToCSP φ ∈ CSPDecision ↔ φ ∈ SAT := by
  rw [← satToReoptCSPPlus_mem_iff φ]
  have hval := satToReoptCSPKPlus_valid 1 φ
  obtain ⟨sNew, hsNew⟩ := List.length_eq_one_iff.mp hval.2.2.1
  have hv :
      let q := (satToReoptCSPPlus φ).1
      q.orig.WellFormed ∧ q.orig.IsOptPat q.optPat ∧ q.newSeq ∉ q.orig.seqs ∧
        ∃ n, q.orig.patLen ≤ n ∧ (∀ s ∈ q.orig.seqs, s.length = n) ∧ q.newSeq.length = n := by
    unfold satToReoptCSPPlus
    simp only [hsNew, List.headD_cons]
    refine ⟨hval.1, hval.2.1, hval.2.2.2.2.1 sNew (by simp [hsNew]), ?_⟩
    obtain ⟨n, hln, h1, h2⟩ := hval.2.2.2.2.2
    exact ⟨n, hln, h1, h2 sNew (by simp [hsNew])⟩
  rw [mem_cspDecision_iff, mem_reoptCSPPlusDecision_iff]
  unfold satToCSP
  dsimp only
  constructor
  · rintro ⟨_, v, hvlen, hle⟩
    exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, v, hvlen, hle⟩
  · rintro ⟨hwf, _, hnotmem, ⟨n, hln, h1, h2⟩, v, hvlen, hle⟩
    refine ⟨⟨by simp, ⟨n, hln, fun s hs ↦ ?_⟩, ?_⟩, v, hvlen, hle⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact h1 s hs
      · rw [List.mem_singleton.mp hs]; exact h2
    · rw [List.nodup_append]
      exact ⟨hwf.2.2, List.nodup_singleton _, fun a ha b hb heq ↦
        hnotmem ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩

theorem computableInPolyTime_satToCSP :
    ComputableInPolyTime satToCSP encCNF (encPair encEncodedCSPInstance encNat) := by
  have hr := computableInPolyTime_satToReoptCSPPlus
  have h1 := ComputableInPolyTime.fst' hr
  have h2 := ComputableInPolyTime.snd' hr
  have horig := encEncodedReoptPlus_orig_polyTime h1
  have hseqs := encEncodedCSPInstance_seqs_polyTime horig
  have hl := encEncodedCSPInstance_patLen_polyTime horig
  have hnew := encEncodedReoptPlus_newSeq_polyTime h1
  have hseqs' := (ComputableInPolyTime.listAppend (encList encNat)).comp
    (hseqs.prod (ComputableInPolyTime.cons' hnew (ComputableInPolyTime.const [])))
  exact (encEncodedCSPInstance_mk_polyTime hseqs' hl).prod h2

/-- `SAT ≤_P CSPDecision`. -/
theorem polyTimeReducible_SAT_csp :
    PolyTimeReducible encCNF (encPair encEncodedCSPInstance encNat) SAT CSPDecision :=
  ⟨satToCSP, computableInPolyTime_satToCSP, fun φ ↦ (satToCSP_mem_iff φ).symm⟩

/-- `CSPDecision` is NP-hard under polynomial-time many-one reductions (`main.tex:249`). -/
theorem cspDecision_npHard :
    NPHard (encPair encEncodedCSPInstance encNat) CSPDecision :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_csp

/-- Paper's Cook/Turing reduction for **Theorem 2** (`thm:hard`, `main.tex:251–258`):
if `Reopt-CSP_{M_+}` admits a polynomial-time exact solver `reopt`, then every problem in `NP`
belongs to `P`. -/
theorem reoptCSPPlus_polyTime_implies_NP_subset_P
    (reopt : EncodedReoptPlus → List ℕ)
    (hpoly : ComputableInPolyTime reopt encEncodedReoptPlus (encList encNat))
    (hopt : ∀ q, IsValidReoptPlus q →
      (⟨q.orig.seqs ++ [q.newSeq], q.orig.patLen⟩ : EncodedCSPInstance).IsOptPat (reopt q)) :
    ∀ {α : Type} {enc : α ↪ List Bool} {A : Set α}, A ∈ NP enc → A ∈ P enc := by
  intro α enc A hA
  have hcspP : CSPDecision ∈ P (encPair encEncodedCSPInstance encNat) :=
    cspDecision_mem_P_of_polyTime_reoptSolver reopt hpoly hopt
  have hred : PolyTimeReducible enc (encPair encEncodedCSPInstance encNat) A CSPDecision :=
    cspDecision_npHard enc A hA
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨dec, hdec, hdec_iff⟩ := hcspP
  exact ⟨fun a ↦ dec (f a), hdec.comp hf, fun a ↦ (hiff a).trans (hdec_iff (f a))⟩

/-! ### Non-vacuity witness for `ReoptCSPPlusDecision` -/

/-- Non-vacuity witness showing `satToReoptCSPPlus` maps a nontrivial satisfiable 2-variable CNF
to a YES instance of `ReoptCSPPlusDecision`, and an unsatisfiable 2-clause CNF to a NO instance. -/
theorem reoptCSPPlus_nonvacuity_witness :
    satToReoptCSPPlus [[(0, true), (1, false)], [(0, false)]] ∈ ReoptCSPPlusDecision ∧
    satToReoptCSPPlus [[(0, true)], [(0, false)]] ∉ ReoptCSPPlusDecision := by
  rw [satToReoptCSPPlus_mem_iff, satToReoptCSPPlus_mem_iff]
  constructor
  · exact ⟨fun _ ↦ false, by decide⟩
  · rintro ⟨σ, hσ⟩
    simp [CNF.eval, Clause.eval, Literal.eval] at hσ

end Papers.arxiv_1603_02457
