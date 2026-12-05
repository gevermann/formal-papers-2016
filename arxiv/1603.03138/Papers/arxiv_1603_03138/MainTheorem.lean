module

import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_1603_03138.Defs
public import Papers.arxiv_1603_03138.Example
import Papers.arxiv_1603_03138.HasVector

/-!
# Main Theorem: Color Symmetry and Parity in Reduced-Expression Graphs

This module completes the unconditional proof of Theorem 2.3 (Sections 2 and 5) of Alexander
Postnikov and Darij Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé*
(`arXiv:1603.03138v6`, `bcl.tex`, dated October 25, 2017 with corrections June 13, 2026; published
in *New York Journal of Mathematics*, Vol. 23 (2017), pp. 1581–1610), for an arbitrary Coxeter
system `cs : CoxeterSystem M W` without finiteness assumptions on `B` or `W`.

It also establishes joint non-vacuity of Theorem 2.3 on genuine intended-domain objects in both
regimes:
1. Self-opposite colors ($c = c^{\mathrm{op}}$): the $S_5$ 8-cycle for $w = (3, 2, 1, 5, 4)$ from
   Section 1, with `2` adjacent moves and `6` distant moves.
2. Non-self-opposite colors ($c \ne c^{\mathrm{op}}$): the type-$B_2 = I_2(4)$ Coxeter system on its
   longest element `[0, 1, 0, 1]`, where the two simple reflections are non-conjugate and the
   2-cycle uses `1` arc of color `c` and `1` arc of color $c^{\mathrm{op}}$.

## Main results

* `Papers.arxiv_1603_03138.ReducedWordCycle.countColor_eq_countColor_op`:
  Theorem 2.3(a) — every directed cycle in $\mathcal{R}(w)$ contains equally many arcs colored
  `c` and `braidColorOp cs c`.
* `Papers.arxiv_1603_03138.ReducedWordCycle.even_countColorPair`:
  Theorem 2.3(b) — every directed cycle in $\mathcal{R}(w)$ contains an even number of arcs whose
  color belongs to `{c, braidColorOp cs c}`.
* `Papers.arxiv_1603_03138.ReducedWordCycle.thm_BCL`:
  combined statement of Theorem 2.3(a) and Theorem 2.3(b).
* `Papers.arxiv_1603_03138.s5ExampleCycle`, `Papers.arxiv_1603_03138.s5AdjColor`,
  `Papers.arxiv_1603_03138.s5DistColor`, `Papers.arxiv_1603_03138.s5ExampleCycle_countColor_adj`,
  `Papers.arxiv_1603_03138.s5ExampleCycle_countColor_dist`:
  non-vacuity witness in $S_5$ with $c = c^{\mathrm{op}}$.
* `Papers.arxiv_1603_03138.b2Color01`, `Papers.arxiv_1603_03138.b2Color01_ne_op`,
  `Papers.arxiv_1603_03138.b2ExampleCycle`, `Papers.arxiv_1603_03138.b2ExampleCycle_counts`:
  non-vacuity witness in $B_2$ with $c \ne c^{\mathrm{op}}$.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem

section MainTheorem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma sum_fin_sub_eq {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (f : Fin (n + 1) → G),
      (∑ i : Fin n, (f i.succ - f i.castSucc)) =
        f ⟨n, Nat.lt_succ_self n⟩ - f ⟨0, Nat.zero_lt_succ n⟩
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_fin_sub_eq (fun i : Fin (n + 1) ↦ f i.castSucc)
    change (∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc)) + _ = _
    rw [hih]
    have hlast : (Fin.last n).castSucc = ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
    have hsucc : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc =
        ⟨0, Nat.zero_lt_succ (n + 1)⟩ := rfl
    have hn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc =
        ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
    rw [hlast, hsucc, h0, hn]
    abel

/-- Theorem 2.3(a): for any element `w : W`, any directed cycle `C` in the reduced-expression
graph $\mathcal{R}(w)$, and any arc color `c : BraidColor cs`, the number of arcs in `C` colored
`c` equals the number of arcs in `C` colored `braidColorOp cs c`. -/
theorem ReducedWordCycle.countColor_eq_countColor_op {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    C.countColor c = C.countColor (braidColorOp cs c) := by
  classical
  let cN : Set (conjBraidPairs cs) := colorToConjClass cs c
  have hstep : ∀ i : Fin C.length,
      coordSum cs cN (hasVec cs (C.vertex i.succ).1) -
          coordSum cs cN (hasVec cs (C.vertex i.castSucc).1) =
        (if C.color i = braidColorOp cs c then (1 : ℤ) else 0) -
          (if C.color i = c then (1 : ℤ) else 0) := by
    intro i
    obtain ⟨p, hp_col, hmove⟩ := (reducedWordArc_iff cs _ _ _).mp (C.arc i)
    obtain ⟨q, hvec⟩ := exists_hasVec_eq_sub_add cs (C.vertex i.castSucc) (C.vertex i.succ) p hmove
    let p' : conjBraidPairs cs :=
      ⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
        conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩
    let p'_swap : conjBraidPairs cs :=
      ⟨(q * p.1.2 * q⁻¹, q * p.1.1 * q⁻¹),
        conjBraidPairs_conj_mem cs q
          (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr p.2))⟩
    have hdiff :
        coordSum cs cN (hasVec cs (C.vertex i.succ).1) -
            coordSum cs cN (hasVec cs (C.vertex i.castSucc).1) =
          coordSum cs cN (Finsupp.single p'_swap 1) -
            coordSum cs cN (Finsupp.single p' 1) := by
      rw [hvec, coordSum_add, coordSum_sub]
      ring
    have hp1 : p' ∈ cN ↔ C.color i = c := by
      simpa [cN, p', hp_col] using mem_colorToConjClass_iff_eq_braidColorMk cs p q c
    have hp2 : p'_swap ∈ cN ↔ C.color i = braidColorOp cs c := by
      simpa [cN, p'_swap, hp_col] using swap_mem_colorToConjClass_iff_eq_braidColorOp cs p q c
    rw [hdiff, coordSum_single, coordSum_single]
    simp only [hp1, hp2]
  have htel :
      (∑ i : Fin C.length,
        (coordSum cs cN (hasVec cs (C.vertex i.succ).1) -
          coordSum cs cN (hasVec cs (C.vertex i.castSucc).1))) = 0 := by
    rw [sum_fin_sub_eq (fun j : Fin (C.length + 1) ↦ coordSum cs cN (hasVec cs (C.vertex j).1)),
      C.closed, sub_self]
  have hsum :
      (∑ i : Fin C.length,
        ((if C.color i = braidColorOp cs c then (1 : ℤ) else 0) -
          (if C.color i = c then (1 : ℤ) else 0))) = 0 := by
    calc
      (∑ i : Fin C.length,
          ((if C.color i = braidColorOp cs c then (1 : ℤ) else 0) -
            (if C.color i = c then (1 : ℤ) else 0)))
        = ∑ i : Fin C.length,
            (coordSum cs cN (hasVec cs (C.vertex i.succ).1) -
              coordSum cs cN (hasVec cs (C.vertex i.castSucc).1)) :=
          Finset.sum_congr rfl fun i _ ↦ (hstep i).symm
      _ = 0 := htel
  rw [Finset.sum_sub_distrib] at hsum
  have hc1 : (C.countColor c : ℤ) = ∑ i : Fin C.length, if C.color i = c then (1 : ℤ) else 0 := by
    rw [C.countColor_eq_sum c, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hc2 :
      (C.countColor (braidColorOp cs c) : ℤ) =
        ∑ i : Fin C.length, if C.color i = braidColorOp cs c then (1 : ℤ) else 0 := by
    rw [C.countColor_eq_sum (braidColorOp cs c), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [← hc1, ← hc2] at hsum
  omega

/-- Theorem 2.3(b): for any element `w : W`, any directed cycle `C` in the reduced-expression
graph $\mathcal{R}(w)$, and any arc color `c : BraidColor cs`, the number of arcs in `C` whose
color belongs to `{c, braidColorOp cs c}` is even. -/
theorem ReducedWordCycle.even_countColorPair {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    Even (C.countColorPair c) := by
  classical
  by_cases hcc : c = braidColorOp cs c
  · let d : Set (conjBraidPairs cs) :=
      {r : conjBraidPairs cs | r ∈ colorToConjClass cs c ∧ WellOrderingRel r.1.1 r.1.2}
    have hstep : ∀ i : Fin C.length,
        ((coordSum cs d (hasVec cs (C.vertex i.succ).1) -
            coordSum cs d (hasVec cs (C.vertex i.castSucc).1) : ℤ) : ZMod 2) =
          if C.color i = c then (1 : ZMod 2) else 0 := by
      intro i
      obtain ⟨p, hp_col, hmove⟩ := (reducedWordArc_iff cs _ _ _).mp (C.arc i)
      obtain ⟨q, hvec⟩ :=
        exists_hasVec_eq_sub_add cs (C.vertex i.castSucc) (C.vertex i.succ) p hmove
      let p' : conjBraidPairs cs :=
        ⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
          conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩
      let p'_swap : conjBraidPairs cs :=
        ⟨(q * p.1.2 * q⁻¹, q * p.1.1 * q⁻¹),
          conjBraidPairs_conj_mem cs q
            (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr p.2))⟩
      have hdiff :
          coordSum cs d (hasVec cs (C.vertex i.succ).1) -
              coordSum cs d (hasVec cs (C.vertex i.castSucc).1) =
            coordSum cs d (Finsupp.single p'_swap 1) -
              coordSum cs d (Finsupp.single p' 1) := by
        rw [hvec, coordSum_add, coordSum_sub]
        ring
      have hp1 : p' ∈ colorToConjClass cs c ↔ C.color i = c := by
        simpa [p', hp_col] using mem_colorToConjClass_iff_eq_braidColorMk cs p q c
      have hp2 : p'_swap ∈ colorToConjClass cs c ↔ C.color i = c := by
        have h' := swap_mem_colorToConjClass_iff_eq_braidColorOp cs p q c
        simpa [p'_swap, hp_col, ← hcc] using h'
      have hne_coords : q * p.1.1 * q⁻¹ ≠ q * p.1.2 * q⁻¹ := conjBraidPairs_ne cs p'.2
      rw [hdiff, coordSum_single, coordSum_single]
      by_cases hci : C.color i = c
      · have h1c : p' ∈ colorToConjClass cs c := hp1.mpr hci
        have h2c : p'_swap ∈ colorToConjClass cs c := hp2.mpr hci
        rcases trichotomous_of WellOrderingRel (q * p.1.1 * q⁻¹) (q * p.1.2 * q⁻¹) with
            hlt | heq_coords | hgt
        · have hnot : ¬ WellOrderingRel (q * p.1.2 * q⁻¹) (q * p.1.1 * q⁻¹) :=
            asymm_of WellOrderingRel hlt
          have hmem1 : p' ∈ d := ⟨h1c, hlt⟩
          have hmem2 : p'_swap ∉ d := fun h ↦ hnot h.2
          simp only [hci, ↓reduceIte, hmem2, hmem1]
          decide
        · exact False.elim (hne_coords heq_coords)
        · have hnot : ¬ WellOrderingRel (q * p.1.1 * q⁻¹) (q * p.1.2 * q⁻¹) :=
            asymm_of WellOrderingRel hgt
          have hmem1 : p' ∉ d := fun h ↦ hnot h.2
          have hmem2 : p'_swap ∈ d := ⟨h2c, hgt⟩
          simp only [hci, ↓reduceIte, hmem2, hmem1]
          decide
      · have hmem1 : p' ∉ d := fun h ↦ hci (hp1.mp h.1)
        have hmem2 : p'_swap ∉ d := fun h ↦ hci (hp2.mp h.1)
        simp [hci, hmem1, hmem2]
    have htel :
        (∑ i : Fin C.length,
          (coordSum cs d (hasVec cs (C.vertex i.succ).1) -
            coordSum cs d (hasVec cs (C.vertex i.castSucc).1))) = 0 := by
      rw [sum_fin_sub_eq (fun j : Fin (C.length + 1) ↦ coordSum cs d (hasVec cs (C.vertex j).1)),
        C.closed, sub_self]
    have hzmod : ((C.countColor c : ℕ) : ZMod 2) = 0 := by
      rw [C.countColor_eq_sum c, Nat.cast_sum]
      calc
        (∑ i : Fin C.length, ((if C.color i = c then 1 else 0 : ℕ) : ZMod 2))
          = ∑ i : Fin C.length, if C.color i = c then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ i : Fin C.length,
              ((coordSum cs d (hasVec cs (C.vertex i.succ).1) -
                coordSum cs d (hasVec cs (C.vertex i.castSucc).1) : ℤ) : ZMod 2) :=
            Finset.sum_congr rfl fun i _ ↦ (hstep i).symm
        _ = ((∑ i : Fin C.length,
                (coordSum cs d (hasVec cs (C.vertex i.succ).1) -
                  coordSum cs d (hasVec cs (C.vertex i.castSucc).1)) : ℤ) : ZMod 2) := by
            rw [Int.cast_sum]
        _ = 0 := by rw [htel, Int.cast_zero]
    rw [C.countColorPair_eq_of_eq hcc]
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (C.countColor c) 2).mp hzmod)
  · rw [C.countColorPair_eq_add_of_ne hcc, C.countColor_eq_countColor_op c]
    exact ⟨C.countColor (braidColorOp cs c), rfl⟩

/-- Theorem 2.3 (combined): color symmetry and color-pair parity for reduced-expression cycles.
For any element `w : W`, any directed cycle `C` in the reduced-expression graph $\mathcal{R}(w)$,
and any arc color `c : BraidColor cs`, (a) `C` contains as many arcs colored `c` as arcs colored
`braidColorOp cs c`, and (b) the total number of arcs in `C` whose color belongs to
`{c, braidColorOp cs c}` is even. -/
theorem ReducedWordCycle.thm_BCL {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    C.countColor c = C.countColor (braidColorOp cs c) ∧ Even (C.countColorPair c) :=
  ⟨C.countColor_eq_countColor_op c, C.even_countColorPair c⟩

end MainTheorem

section NonVacuity

/-! ### Joint intended-domain non-vacuity witnesses -/

private lemma mod8_add_one (j : Fin 8) :
    Fin.ofNat 8 (j.1 + 1) = j + 1 := by
  fin_cases j <;> rfl

private lemma s5ExampleCycleMove_spec (i : Fin 8) :
    (s5ExampleCycleMove i).1 ≠ (s5ExampleCycleMove i).2 ∧
      CoxeterMatrix.A 4 (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2 ≠ 0 := by
  obtain ⟨_, _, hne, hM, _, _⟩ :=
    (isBraidMoveAt_iff (CoxeterMatrix.A 4) (s5ExampleCycleMove i).1
      (s5ExampleCycleMove i).2 (s5ExampleCycleWord i)
      (s5ExampleCycleWord (i + 1))).mp (isBraidMoveAt_s5ExampleCycle i)
  exact ⟨hne, hM⟩

/-- The $S_5$ motivating 8-cycle for `permS5Example` packaged as a `ReducedWordCycle` in
$\mathcal{R}(\mathrm{permS5Example})$. -/
noncomputable def s5ExampleCycle :
    ReducedWordCycle (TauCeti.permCoxeterSystem 5) permS5Example where
  length := 8
  vertex j :=
    ⟨s5ExampleCycleWord (Fin.ofNat 8 j.1),
      isReduced_s5ExampleCycleWord _,
      wordProd_s5ExampleCycleWord _⟩
  color i :=
    braidColorMk (TauCeti.permCoxeterSystem 5)
      ⟨((TauCeti.permCoxeterSystem 5).simple (s5ExampleCycleMove i).1,
        (TauCeti.permCoxeterSystem 5).simple (s5ExampleCycleMove i).2),
        (simple_mem_braidPairs_iff (TauCeti.permCoxeterSystem 5)).mpr
          ⟨(s5ExampleCycleMove_spec i).1, (s5ExampleCycleMove_spec i).2⟩⟩
  closed := by
    apply Subtype.ext
    rfl
  arc i := by
    rw [reducedWordArc_iff]
    refine ⟨⟨((TauCeti.permCoxeterSystem 5).simple (s5ExampleCycleMove i).1,
      (TauCeti.permCoxeterSystem 5).simple (s5ExampleCycleMove i).2),
      (simple_mem_braidPairs_iff (TauCeti.permCoxeterSystem 5)).mpr
        ⟨(s5ExampleCycleMove_spec i).1, (s5ExampleCycleMove_spec i).2⟩⟩, rfl, ?_⟩
    rw [isSimpleBraidMove_iff]
    refine ⟨(s5ExampleCycleMove i).1, (s5ExampleCycleMove i).2, rfl, rfl, ?_⟩
    have hleft : Fin.ofNat 8 i.castSucc.1 = i := by
      ext
      simp
    have hright : Fin.ofNat 8 i.succ.1 = i + 1 := mod8_add_one i
    change IsBraidMoveAt (CoxeterMatrix.A 4) (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2
      (s5ExampleCycleWord (Fin.ofNat 8 i.castSucc.1))
      (s5ExampleCycleWord (Fin.ofNat 8 i.succ.1))
    rw [hleft, hright]
    exact isBraidMoveAt_s5ExampleCycle i

/-- The adjacent braid-move color `[(s_0, s_1)]` in `TauCeti.permCoxeterSystem 5`. -/
noncomputable def s5AdjColor : BraidColor (TauCeti.permCoxeterSystem 5) :=
  braidColorMk (TauCeti.permCoxeterSystem 5)
    ⟨((TauCeti.permCoxeterSystem 5).simple 0, (TauCeti.permCoxeterSystem 5).simple 1),
      (simple_mem_braidPairs_iff (TauCeti.permCoxeterSystem 5)).mpr
        ⟨by decide, by rw [TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)]; omega⟩⟩

/-- The distant commuting braid-move color `[(s_0, s_2)]` in `TauCeti.permCoxeterSystem 5`. -/
noncomputable def s5DistColor : BraidColor (TauCeti.permCoxeterSystem 5) :=
  braidColorMk (TauCeti.permCoxeterSystem 5)
    ⟨((TauCeti.permCoxeterSystem 5).simple 0, (TauCeti.permCoxeterSystem 5).simple 2),
      (simple_mem_braidPairs_iff (TauCeti.permCoxeterSystem 5)).mpr
        ⟨by decide, by rw [TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide))]; omega⟩⟩

/-- The adjacent and distant braid-move colors in $S_5$ are distinct. -/
theorem s5AdjColor_ne_s5DistColor : s5AdjColor ≠ s5DistColor := by
  intro h
  rw [s5AdjColor, s5DistColor, braidColorMk_eq_iff,
    permCoxeterSystem_simConj_iff 5 (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
    TauCeti.coxeterMatrixA_eq_three (Or.inl rfl),
    TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide))] at h
  omega

/-- Every color in $S_5$ is self-opposite: `braidColorOp _ s5AdjColor = s5AdjColor` and
`braidColorOp _ s5DistColor = s5DistColor`. -/
theorem braidColorOp_s5_eq :
    braidColorOp (TauCeti.permCoxeterSystem 5) s5AdjColor = s5AdjColor ∧
      braidColorOp (TauCeti.permCoxeterSystem 5) s5DistColor = s5DistColor := by
  constructor
  · rw [s5AdjColor, braidColorOp_mk, braidColorMk_eq_iff]
    exact permCoxeterSystem_simConj_swap 5 (by decide : (1 : Fin 4) ≠ 0)
  · rw [s5DistColor, braidColorOp_mk, braidColorMk_eq_iff]
    exact permCoxeterSystem_simConj_swap 5 (by decide : (2 : Fin 4) ≠ 0)

/-- In `s5ExampleCycle`, the self-opposite adjacent color occurs `2` times (and `countColorPair`
is `2`). -/
theorem s5ExampleCycle_countColor_adj :
    s5ExampleCycle.countColor s5AdjColor = 2 ∧
      s5ExampleCycle.countColorPair s5AdjColor = 2 := by
  have hiff : ∀ i : Fin 8, s5ExampleCycle.color i = s5AdjColor ↔
      CoxeterMatrix.A 4 (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2 = 3 := by
    intro i
    change braidColorMk (TauCeti.permCoxeterSystem 5) _ = s5AdjColor ↔ _
    rw [s5AdjColor, braidColorMk_eq_iff]
    rw [permCoxeterSystem_simConj_iff 5 (s5ExampleCycleMove_spec i).1 (by decide : (0 : Fin 4) ≠ 1),
      show CoxeterMatrix.A (5 - 1) (0 : Fin 4) 1 = 3 by decide]
  have hcnt : s5ExampleCycle.countColor s5AdjColor = 2 := by
    classical
    rw [ReducedWordCycle.countColor_eq_sum]
    change (∑ i : Fin 8, if s5ExampleCycle.color i = s5AdjColor then 1 else 0) = 2
    have hsum :
        (∑ i : Fin 8, if s5ExampleCycle.color i = s5AdjColor then 1 else 0) =
          ∑ i : Fin 8,
            if CoxeterMatrix.A 4 (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2 = 3
            then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hiff i]
    rw [hsum, ← Finset.card_filter]
    exact s5ExampleCycleMove_card_adjacent
  rw [s5ExampleCycle.countColorPair_eq_of_eq braidColorOp_s5_eq.1.symm]
  exact ⟨hcnt, hcnt⟩

/-- In `s5ExampleCycle`, the self-opposite distant color occurs `6` times (and `countColorPair`
is `6`). -/
theorem s5ExampleCycle_countColor_dist :
    s5ExampleCycle.countColor s5DistColor = 6 ∧
      s5ExampleCycle.countColorPair s5DistColor = 6 := by
  have hiff : ∀ i : Fin 8, s5ExampleCycle.color i = s5DistColor ↔
      CoxeterMatrix.A 4 (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2 = 2 := by
    intro i
    change braidColorMk (TauCeti.permCoxeterSystem 5) _ = s5DistColor ↔ _
    rw [s5DistColor, braidColorMk_eq_iff]
    rw [permCoxeterSystem_simConj_iff 5 (s5ExampleCycleMove_spec i).1 (by decide : (0 : Fin 4) ≠ 2),
      show CoxeterMatrix.A (5 - 1) (0 : Fin 4) 2 = 2 by decide]
  have hcnt : s5ExampleCycle.countColor s5DistColor = 6 := by
    classical
    rw [ReducedWordCycle.countColor_eq_sum]
    change (∑ i : Fin 8, if s5ExampleCycle.color i = s5DistColor then 1 else 0) = 6
    have hsum :
        (∑ i : Fin 8, if s5ExampleCycle.color i = s5DistColor then 1 else 0) =
          ∑ i : Fin 8,
            if CoxeterMatrix.A 4 (s5ExampleCycleMove i).1 (s5ExampleCycleMove i).2 = 2
            then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hiff i]
    rw [hsum, ← Finset.card_filter]
    exact s5ExampleCycleMove_card_distant
  rw [s5ExampleCycle.countColorPair_eq_of_eq braidColorOp_s5_eq.2.symm]
  exact ⟨hcnt, hcnt⟩

private lemma coxeterMatrixB2_01 : CoxeterMatrix.B 2 0 1 = 4 := by decide

private lemma coxeterMatrixB2_10 : CoxeterMatrix.B 2 1 0 = 4 := by decide

private lemma leftBraidWord_B2_01 : leftBraidWord (CoxeterMatrix.B 2) 0 1 = [0, 1, 0, 1] := by
  simp only [leftBraidWord_def, coxeterMatrixB2_01, leftAlternatingWord_succ,
    leftAlternatingWord_zero]

private lemma leftBraidWord_B2_10 : leftBraidWord (CoxeterMatrix.B 2) 1 0 = [1, 0, 1, 0] := by
  simp only [leftBraidWord_def, coxeterMatrixB2_10, leftAlternatingWord_succ,
    leftAlternatingWord_zero]

/-- The arc color `[(s_0, s_1)]` in the type-$B_2 = I_2(4)$ Coxeter system. -/
def b2Color01 : BraidColor (CoxeterMatrix.B 2).toCoxeterSystem :=
  braidColorMk (CoxeterMatrix.B 2).toCoxeterSystem
    ⟨((CoxeterMatrix.B 2).toCoxeterSystem.simple 0,
      (CoxeterMatrix.B 2).toCoxeterSystem.simple 1),
      (simple_mem_braidPairs_iff (CoxeterMatrix.B 2).toCoxeterSystem).mpr
        ⟨by decide, by rw [coxeterMatrixB2_01]; omega⟩⟩

/-- In $B_2 = I_2(4)$, the two simple reflections are not conjugate, so `b2Color01` is strictly
distinct from its opposite color `braidColorOp _ b2Color01`. -/
theorem b2Color01_ne_op :
    b2Color01 ≠ braidColorOp (CoxeterMatrix.B 2).toCoxeterSystem b2Color01 := by
  intro heq
  rw [b2Color01, braidColorOp_mk, braidColorMk_eq_iff] at heq
  obtain ⟨q, h01, _⟩ := heq
  let f : Fin 2 → Multiplicative (ZMod 2) :=
    fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 0
  have hf : (CoxeterMatrix.B 2).IsLiftable f := by
    intro i j
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h4 : (4 : ℕ) • (1 : ZMod 2) = 0 := by decide
    fin_cases i <;> fin_cases j
    · simp [f, ← ofAdd_add, h11]
    · simp [f, coxeterMatrixB2_01, ← ofAdd_nsmul, h4]
    · simp [f, coxeterMatrixB2_10, ← ofAdd_nsmul, h4]
    · simp [f]
  let φ : (CoxeterMatrix.B 2).Group →* Multiplicative (ZMod 2) :=
    (CoxeterMatrix.B 2).toCoxeterSystem.lift ⟨f, hf⟩
  have hφ : φ (q * (CoxeterMatrix.B 2).toCoxeterSystem.simple 0 * q⁻¹) =
      φ ((CoxeterMatrix.B 2).toCoxeterSystem.simple 1) := congrArg φ h01
  have hleft :
      φ (q * (CoxeterMatrix.B 2).toCoxeterSystem.simple 0 * q⁻¹) = Multiplicative.ofAdd 1 := by
    rw [map_mul, map_mul, map_inv, mul_comm (φ q), mul_assoc, mul_inv_cancel, mul_one,
      CoxeterSystem.lift_apply_simple]
    rfl
  have hright : φ ((CoxeterMatrix.B 2).toCoxeterSystem.simple 1) = Multiplicative.ofAdd 0 := by
    rw [CoxeterSystem.lift_apply_simple]
    rfl
  have h0eq1 : Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2) :=
    hleft.symm.trans (hφ.trans hright)
  exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h0eq1)

/-- The 2-cycle `[0, 1, 0, 1] → [1, 0, 1, 0] → [0, 1, 0, 1]` on the longest element of $B_2$
packaged as a `ReducedWordCycle`. -/
def b2ExampleCycle :
    ReducedWordCycle (CoxeterMatrix.B 2).toCoxeterSystem
      ((CoxeterMatrix.B 2).toCoxeterSystem.wordProd [0, 1, 0, 1]) where
  length := 2
  vertex
    | 0 => ⟨[0, 1, 0, 1],
        (show leftBraidWord (CoxeterMatrix.B 2) 0 1 = [0, 1, 0, 1] by
          simp only [leftBraidWord_def, coxeterMatrixB2_01, leftAlternatingWord_succ,
            leftAlternatingWord_zero]) ▸
          isReduced_leftBraidWord (CoxeterMatrix.B 2).toCoxeterSystem 0 1,
        rfl⟩
    | 1 => ⟨[1, 0, 1, 0],
        (show leftBraidWord (CoxeterMatrix.B 2) 1 0 = [1, 0, 1, 0] by
          simp only [leftBraidWord_def, coxeterMatrixB2_10, leftAlternatingWord_succ,
            leftAlternatingWord_zero]) ▸
          isReduced_leftBraidWord (CoxeterMatrix.B 2).toCoxeterSystem 1 0,
        by
          have h01 : leftBraidWord (CoxeterMatrix.B 2) 0 1 = [0, 1, 0, 1] := by
            simp only [leftBraidWord_def, coxeterMatrixB2_01, leftAlternatingWord_succ,
              leftAlternatingWord_zero]
          have h10 : leftBraidWord (CoxeterMatrix.B 2) 1 0 = [1, 0, 1, 0] := by
            simp only [leftBraidWord_def, coxeterMatrixB2_10, leftAlternatingWord_succ,
              leftAlternatingWord_zero]
          rw [← h10, ← h01]
          exact (wordProd_leftBraidWord_eq (CoxeterMatrix.B 2).toCoxeterSystem 0 1).symm⟩
    | 2 => ⟨[0, 1, 0, 1],
        (show leftBraidWord (CoxeterMatrix.B 2) 0 1 = [0, 1, 0, 1] by
          simp only [leftBraidWord_def, coxeterMatrixB2_01, leftAlternatingWord_succ,
            leftAlternatingWord_zero]) ▸
          isReduced_leftBraidWord (CoxeterMatrix.B 2).toCoxeterSystem 0 1,
        rfl⟩
  color
    | 0 => b2Color01
    | 1 => braidColorOp (CoxeterMatrix.B 2).toCoxeterSystem b2Color01
  closed := rfl
  arc i := by
    rw [reducedWordArc_iff]
    fin_cases i
    · refine ⟨⟨((CoxeterMatrix.B 2).toCoxeterSystem.simple 0,
          (CoxeterMatrix.B 2).toCoxeterSystem.simple 1),
          (simple_mem_braidPairs_iff (CoxeterMatrix.B 2).toCoxeterSystem).mpr
            ⟨by decide, by rw [coxeterMatrixB2_01]; omega⟩⟩, rfl, ?_⟩
      rw [isSimpleBraidMove_iff]
      refine ⟨0, 1, rfl, rfl, ?_⟩
      rw [isBraidMoveAt_iff]
      refine ⟨[], [], by decide, by rw [coxeterMatrixB2_01]; omega, ?_, ?_⟩
      · simpa using leftBraidWord_B2_01.symm
      · simpa using leftBraidWord_B2_10.symm
    · refine ⟨⟨((CoxeterMatrix.B 2).toCoxeterSystem.simple 1,
          (CoxeterMatrix.B 2).toCoxeterSystem.simple 0),
          (simple_mem_braidPairs_iff (CoxeterMatrix.B 2).toCoxeterSystem).mpr
            ⟨by decide, by rw [coxeterMatrixB2_10]; omega⟩⟩,
          by simp [b2Color01, braidColorOp_mk], ?_⟩
      rw [isSimpleBraidMove_iff]
      refine ⟨1, 0, rfl, rfl, ?_⟩
      rw [isBraidMoveAt_iff]
      refine ⟨[], [], by decide, by rw [coxeterMatrixB2_10]; omega, ?_, ?_⟩
      · simpa using leftBraidWord_B2_10.symm
      · simpa using leftBraidWord_B2_01.symm

/-- In `b2ExampleCycle`, the distinct colors `b2Color01` and `braidColorOp _ b2Color01` each occur
`1` time, and the color pair occurs `2` times. -/
theorem b2ExampleCycle_counts :
    b2ExampleCycle.countColor b2Color01 = 1 ∧
      b2ExampleCycle.countColor (braidColorOp (CoxeterMatrix.B 2).toCoxeterSystem b2Color01) = 1 ∧
      b2ExampleCycle.countColorPair b2Color01 = 2 := by
  have h1 : b2ExampleCycle.countColor b2Color01 = 1 := by
    classical
    rw [ReducedWordCycle.countColor_eq_sum]
    change (∑ i : Fin 2, if b2ExampleCycle.color i = b2Color01 then 1 else 0) = 1
    rw [Fin.sum_univ_two]
    have h0 : b2ExampleCycle.color (0 : Fin 2) = b2Color01 := rfl
    have h1' : b2ExampleCycle.color (1 : Fin 2) =
        braidColorOp (CoxeterMatrix.B 2).toCoxeterSystem b2Color01 := rfl
    simp [h0, h1', b2Color01_ne_op.symm]
  have h2 :
      b2ExampleCycle.countColor (braidColorOp (CoxeterMatrix.B 2).toCoxeterSystem b2Color01) = 1 :=
    (b2ExampleCycle.countColor_eq_countColor_op b2Color01).symm.trans h1
  have h3 : b2ExampleCycle.countColorPair b2Color01 = 2 := by
    rw [b2ExampleCycle.countColorPair_eq_add_of_ne b2Color01_ne_op, h1, h2]
  exact ⟨h1, h2, h3⟩

end NonVacuity

end Papers.arxiv_1603_03138
