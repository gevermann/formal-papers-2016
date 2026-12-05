module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.ComplexityEnc
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_1612_08154.ComplexityPSPACEGraph
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4: Deciding FDFA Saturation in `PSPACE`

This file formalizes **Theorem 4 (`thm:SaturationIsInPspace`, `main.tex:483-500`)** of Angluin,
Boker, and Fisman (`arXiv:1612.08154`): deciding whether a concrete finite FDFA `F` is saturated
belongs to `Cslib.Complexity.PSPACE encFinFDFA`.

## Main definitions

- `Papers.arxiv_1612_08154.fdfaSaturated`: the FDFA saturation decision problem.

## Main results

- `Papers.arxiv_1612_08154.fdfaSaturated_mem_PSPACE`:
  `fdfaSaturated ∈ Cslib.Complexity.PSPACE encFinFDFA`.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.Complexity Cslib.Reachability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Encodings

public section

/-- **FDFA saturation problem (`thm:SaturationIsInPspace`, `main.tex:483-500`)**:
`F ∈ fdfaSaturated` iff `F.toFDFA.IsSaturated`. -/
@[expose] public def fdfaSaturated : Set FinFDFA :=
  { F | F.toFDFA.IsSaturated }

/-! ### Bounded cycle witness for unsaturation -/

private theorem not_isSaturated_iff_short_cycle (F : FinFDFA) :
    ¬ F.toFDFA.IsSaturated ↔
      ∃ (q q' : Fin F.n) (u v' v'' : List (Fin F.alpha)) (l r : ℕ),
        u.length < F.n ∧
        v'.length ≤ F.n * F.k ^ (2 * F.k) ∧
        v''.length ≤ F.n * F.k ^ (2 * F.k) ∧
        v' ++ v'' ≠ [] ∧
        1 ≤ l ∧ l ≤ F.k ∧
        1 ≤ r ∧ r ≤ F.k ∧
        F.toFDFA.leading.mtr F.initQ u = q ∧
        F.toFDFA.leading.mtr q v' = q' ∧
        F.toFDFA.leading.mtr q' v'' = q ∧
        F.accP q ((F.toFDFA.progress q).mtr (F.initP q) (repeatWord (v' ++ v'') l)) = true ∧
        F.accP q' ((F.toFDFA.progress q').mtr (F.initP q') (repeatWord (v'' ++ v') r)) = false := by
  classical
  rw [FDFA.not_isSaturated_iff_cycle]
  constructor
  · rintro ⟨q, q', u, v', v'', l, r, hulen, hv_ne, hl1, hl_le, hr1, hr_le, hu, hqv', hq'v'',
      hacc1, hacc2⟩
    let X := Fin F.n × (Fin F.k → Fin F.k) × (Fin F.k → Fin F.k)
    let M : FLTS X (Fin F.alpha) :=
      ⟨fun x a => (F.trQ x.1 a, fun p => F.trP q (x.2.1 p) a, fun p => F.trP q' (x.2.2 p) a)⟩
    have hM_mtr : ∀ (x : X) (w : List (Fin F.alpha)),
        M.mtr x w =
          (F.toFDFA.leading.mtr x.1 w,
           fun p => (F.toFDFA.progress q).mtr (x.2.1 p) w,
           fun p => (F.toFDFA.progress q').mtr (x.2.2 p) w) := by
      intro x w
      induction w generalizing x with
      | nil => simp [FLTS.mtr_nil_eq]
      | cons a w ih => exact ih (M.tr x a)
    have hcardX : Fintype.card X = F.n * F.k ^ (2 * F.k) := by
      simp only [X, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← Nat.pow_add, two_mul]
    have hshort : ∀ (s : Fin F.n) (w : List (Fin F.alpha)),
        (w = [] → ∃ y : List (Fin F.alpha), y.length ≤ Fintype.card X ∧
          M.mtr (s, id, id) y = M.mtr (s, id, id) w) ∧
        (w ≠ [] → ∃ y : List (Fin F.alpha), 1 ≤ y.length ∧ y.length ≤ Fintype.card X ∧
          M.mtr (s, id, id) y = M.mtr (s, id, id) w) := by
      intro s w
      refine ⟨fun h => ⟨[], by simp, by simp [h, FLTS.mtr_nil_eq]⟩, fun hne => ?_⟩
      exact FDFA.exists_short_nonempty_mtr M hne rfl
    have hex_y : ∃ y' y'' : List (Fin F.alpha),
        y'.length ≤ Fintype.card X ∧ y''.length ≤ Fintype.card X ∧ y' ++ y'' ≠ [] ∧
        M.mtr (q, id, id) y' = M.mtr (q, id, id) v' ∧
        M.mtr (q', id, id) y'' = M.mtr (q', id, id) v'' := by
      by_cases hv' : v' = []
      · have hv'' : v'' ≠ [] := fun h => hv_ne (by simp [hv', h])
        obtain ⟨y'', hy''1, hy''_le, hy''_eq⟩ := (hshort q' v'').2 hv''
        exact ⟨[], y'', Nat.zero_le _, hy''_le,
          by simpa using List.ne_nil_of_length_pos (by omega : 0 < y''.length),
          by simp [hv'], hy''_eq⟩
      · obtain ⟨y', hy'1, hy'_le, hy'_eq⟩ := (hshort q v').2 hv'
        by_cases hv'' : v'' = []
        · exact ⟨y', [], hy'_le, Nat.zero_le _,
            by simpa using List.ne_nil_of_length_pos (by omega : 0 < y'.length),
            hy'_eq, by simp [hv'']⟩
        · obtain ⟨y'', _, hy''_le, hy''_eq⟩ := (hshort q' v'').2 hv''
          exact ⟨y', y'', hy'_le, hy''_le,
            List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos (by omega)) _,
            hy'_eq, hy''_eq⟩
    obtain ⟨y', y'', hy'_le, hy''_le, hy_ne, hmy', hmy''⟩ := hex_y
    rw [hM_mtr, hM_mtr] at hmy' hmy''
    have hqy' : F.toFDFA.leading.mtr q y' = q' := (congrArg Prod.fst hmy').trans hqv'
    have hq'y'' : F.toFDFA.leading.mtr q' y'' = q := (congrArg Prod.fst hmy'').trans hq'v''
    have hP1' : ∀ p, (F.toFDFA.progress q).mtr p y' = (F.toFDFA.progress q).mtr p v' := fun p =>
      congrFun (congrArg (fun x : X => x.2.1) hmy') p
    have hP1'' : ∀ p, (F.toFDFA.progress q).mtr p y'' = (F.toFDFA.progress q).mtr p v'' := fun p =>
      congrFun (congrArg (fun x : X => x.2.1) hmy'') p
    have hP2' : ∀ p, (F.toFDFA.progress q').mtr p y' = (F.toFDFA.progress q').mtr p v' := fun p =>
      congrFun (congrArg (fun x : X => x.2.2) hmy') p
    have hP2'' : ∀ p, (F.toFDFA.progress q').mtr p y'' = (F.toFDFA.progress q').mtr p v'' :=
      fun p => congrFun (congrArg (fun x : X => x.2.2) hmy'') p
    have hP1_eq : (F.toFDFA.progress q).mtr (F.initP q) (repeatWord (y' ++ y'') l) =
        (F.toFDFA.progress q).mtr (F.initP q) (repeatWord (v' ++ v'') l) := by
      rw [mtr_repeatWord, mtr_repeatWord]
      have hfn : (fun p => (F.toFDFA.progress q).mtr p (y' ++ y'')) =
          (fun p => (F.toFDFA.progress q).mtr p (v' ++ v'')) := by
        funext p; simp only [FLTS.mtr_append_eq, hP1', hP1'']
      rw [hfn]
    have hP2_eq : (F.toFDFA.progress q').mtr (F.initP q') (repeatWord (y'' ++ y') r) =
        (F.toFDFA.progress q').mtr (F.initP q') (repeatWord (v'' ++ v') r) := by
      rw [mtr_repeatWord, mtr_repeatWord]
      have hfn : (fun p => (F.toFDFA.progress q').mtr p (y'' ++ y')) =
          (fun p => (F.toFDFA.progress q').mtr p (v'' ++ v')) := by
        funext p; simp only [FLTS.mtr_append_eq, hP2', hP2'']
      rw [hfn]
    have hacc1' : F.accP q ((F.toFDFA.progress q).mtr (F.initP q) (repeatWord (v' ++ v'') l)) =
        true := hacc1
    have hacc2' : F.accP q' ((F.toFDFA.progress q').mtr (F.initP q') (repeatWord (v'' ++ v') r)) =
        false := by
      cases h : F.accP q' ((F.toFDFA.progress q').mtr (F.initP q') (repeatWord (v'' ++ v') r))
      · rfl
      · exact absurd h hacc2
    refine ⟨q, q', u, y', y'', l, r, by simpa using hulen, hcardX ▸ hy'_le, hcardX ▸ hy''_le,
      hy_ne, hl1, by simpa using hl_le, hr1, by simpa using hr_le, hu, hqy', hq'y'',
      hP1_eq.symm ▸ hacc1', hP2_eq.symm ▸ hacc2'⟩
  · rintro ⟨q, q', u, v', v'', l, r, hulen, _, _, hv_ne, hl1, hl_le, hr1, hr_le, hu, hqv', hq'v'',
      hacc1, hacc2⟩
    refine ⟨q, q', u, v', v'', l, r, by simpa using hulen, hv_ne, hl1, by simpa using hl_le,
      hr1, by simpa using hr_le, hu, hqv', hq'v'', hacc1, ?_⟩
    change F.accP q' ((F.toFDFA.progress q').mtr (F.initP q') (repeatWord (v'' ++ v') r)) ≠ true
    rw [hacc2]
    decide

/-! ### Explicit configuration constructors for completeness -/

private def mkOneHot (n : ℕ) (x : Fin n) : List Bool :=
  List.ofFn fun i : Fin n => decide (x.val = i.val)

private def mkTable (k : ℕ) (f : Fin k → Fin k) : List Bool :=
  (List.finRange k).flatMap fun i => mkOneHot k (f i)

private theorem length_mkOneHot (n : ℕ) (x : Fin n) : (mkOneHot n x).length = n := by
  simp [mkOneHot]

private theorem length_mkTable (k : ℕ) (f : Fin k → Fin k) : (mkTable k f).length = k * k := by
  simp [mkTable, List.length_flatMap, length_mkOneHot]

private theorem getElem?_mkOneHot (n : ℕ) (x : Fin n) {i : ℕ} (hi : i < n) :
    (mkOneHot n x)[i]? = some (decide (x.val = i)) := by
  simp [mkOneHot, hi]

private theorem getElem?_mkTable (k : ℕ) (f : Fin k → Fin k) {i j : ℕ} (hi : i < k) (hj : j < k) :
    (mkTable k f)[i * k + j]? = some (decide ((f ⟨i, hi⟩).val = j)) := by
  rw [mkTable, getElem?_flatMap_const (List.finRange k) (fun a => mkOneHot k (f a)) k
    (fun a _ => length_mkOneHot k (f a)) (by simpa using hi) hj]
  simp [getElem?_mkOneHot k _ hj]

private def mkPhase0 (F : FinFDFA) (cur : Fin F.n) : List Bool :=
  [false, false, false] ++ mkOneHot F.n cur ++ List.replicate (2 * F.n + 3 * F.k * F.k) false

private def mkPhase1 (F : FinFDFA) (flag : Bool) (cur q q' : Fin F.n)
    (t1 t2 : Fin F.k → Fin F.k) : List Bool :=
  [false, true, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q ++ mkOneHot F.n q' ++
  mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k id

private def mkPhase2 (F : FinFDFA) (flag : Bool) (cur q q' : Fin F.n)
    (t1 t2 t3 : Fin F.k → Fin F.k) : List Bool :=
  [true, false, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q ++ mkOneHot F.n q' ++
  mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k t3

private theorem length_mkPhase0 (F : FinFDFA) (cur : Fin F.n) :
    (mkPhase0 F cur).length = satWidth F.n F.k := by
  simp [mkPhase0, satWidth_eq_closed, length_mkOneHot]; omega

private theorem length_mkPhase1 (F : FinFDFA) (flag : Bool) (cur q q' : Fin F.n)
    (t1 t2 : Fin F.k → Fin F.k) :
    (mkPhase1 F flag cur q q' t1 t2).length = satWidth F.n F.k := by
  simp [mkPhase1, satWidth_eq_closed, length_mkOneHot, length_mkTable]; ring

private theorem length_mkPhase2 (F : FinFDFA) (flag : Bool) (cur q q' : Fin F.n)
    (t1 t2 t3 : Fin F.k → Fin F.k) :
    (mkPhase2 F flag cur q q' t1 t2 t3).length = satWidth F.n F.k := by
  simp [mkPhase2, satWidth_eq_closed, length_mkOneHot, length_mkTable]; ring

private theorem getD_append_slice {a b c : List Bool} {idx : ℕ}
    (h1 : a.length ≤ idx) (h2 : idx < a.length + b.length) :
    (a ++ b ++ c).getD idx false = b.getD (idx - a.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right h1, List.getElem?_append_left (by omega)]

private theorem mkPhase0_spec (F : FinFDFA) (cur : Fin F.n) :
    (mkPhase0 F cur).getD 0 false = false ∧
    (mkPhase0 F cur).getD 1 false = false ∧
    (mkPhase0 F cur).getD 2 false = false ∧
    HasOneHot (mkPhase0 F cur) 3 F.n cur ∧
    AllZero (mkPhase0 F cur) (3 + F.n) (2 * F.n + 3 * F.k * F.k) := by
  refine ⟨rfl, rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩
  · have h := getD_append_slice (a := [false, false, false]) (b := mkOneHot F.n cur)
      (c := List.replicate (2 * F.n + 3 * F.k * F.k) false) (idx := 3 + i)
      (by simp) (by simp [length_mkOneHot]; omega)
    rw [mkPhase0, h]
    simp [List.getD_eq_getElem?_getD, getElem?_mkOneHot F.n cur hi]
  · have hlen : ([false, false, false] ++ mkOneHot F.n cur).length = 3 + F.n := by
      simp [length_mkOneHot]; omega
    rw [mkPhase0, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
      show 3 + F.n + i - (3 + F.n) = i by omega]
    simp [hi]

private theorem mkPhase_cfg_spec (F : FinFDFA) (b0 b1 flag : Bool) (cur q q' : Fin F.n)
    (t1 t2 t3 : Fin F.k → Fin F.k) :
    let c := [b0, b1, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q ++ mkOneHot F.n q' ++
      mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k t3
    c.getD 0 false = b0 ∧ c.getD 1 false = b1 ∧ c.getD 2 false = flag ∧
    HasOneHot c 3 F.n cur ∧
    HasOneHot c (3 + F.n) F.n q ∧
    HasOneHot c (3 + 2 * F.n) F.n q' ∧
    HasTable c (3 + 3 * F.n) F.k t1 ∧
    HasTable c (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
    HasTable c (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 := by
  intro c
  refine ⟨rfl, rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi j hj => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · have h : c = [b0, b1, flag] ++ mkOneHot F.n cur ++ (mkOneHot F.n q ++ mkOneHot F.n q' ++
        mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k t3) := by simp [c, List.append_assoc]
    rw [h, getD_append_slice (by simp) (by simp [length_mkOneHot]; omega)]
    simp [List.getD_eq_getElem?_getD, getElem?_mkOneHot F.n cur hi]
  · have h : c = ([b0, b1, flag] ++ mkOneHot F.n cur) ++ mkOneHot F.n q ++
        (mkOneHot F.n q' ++ mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k t3) := by
      simp [c, List.append_assoc]
    have hlen : ([b0, b1, flag] ++ mkOneHot F.n cur).length = 3 + F.n := by
      simp [length_mkOneHot]; omega
    rw [h, getD_append_slice (by omega) (by rw [hlen, length_mkOneHot]; omega), hlen,
      show 3 + F.n + i - (3 + F.n) = i by omega]
    simp [List.getD_eq_getElem?_getD, getElem?_mkOneHot F.n q hi]
  · have h : c = ([b0, b1, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q) ++ mkOneHot F.n q' ++
        (mkTable F.k t1 ++ mkTable F.k t2 ++ mkTable F.k t3) := by
      simp [c, List.append_assoc]
    rw [h, getD_append_slice (by simp [length_mkOneHot]; omega)
      (by simp [length_mkOneHot]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, length_mkOneHot]
    rw [show 3 + 2 * F.n + i - (3 + F.n + F.n) = i by omega]
    simp [List.getD_eq_getElem?_getD, getElem?_mkOneHot F.n q' hi]
  · have h : c = ([b0, b1, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q ++ mkOneHot F.n q') ++
        mkTable F.k t1 ++ (mkTable F.k t2 ++ mkTable F.k t3) := by
      simp [c, List.append_assoc]
    have hij := mul_add_lt_mul hi hj
    rw [h, getD_append_slice (by simp [length_mkOneHot]; omega)
      (by simp [length_mkOneHot, length_mkTable]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, length_mkOneHot]
    rw [show 3 + 3 * F.n + i * F.k + j - (3 + F.n + F.n + F.n) = i * F.k + j by omega]
    simp [List.getD_eq_getElem?_getD, getElem?_mkTable F.k t1 hi hj]
  · have h : c = ([b0, b1, flag] ++ mkOneHot F.n cur ++ mkOneHot F.n q ++ mkOneHot F.n q' ++
        mkTable F.k t1) ++ mkTable F.k t2 ++ mkTable F.k t3 := by
      simp [c, List.append_assoc]
    have hij := mul_add_lt_mul hi hj
    rw [h, getD_append_slice (by simp [length_mkOneHot, length_mkTable]; omega)
      (by simp [length_mkOneHot, length_mkTable]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, length_mkOneHot,
      length_mkTable]
    rw [show 3 + 3 * F.n + F.k * F.k + i * F.k + j - (3 + F.n + F.n + F.n + F.k * F.k) =
        i * F.k + j by omega]
    simp [List.getD_eq_getElem?_getD, getElem?_mkTable F.k t2 hi hj]
  · have h2k : 2 * F.k * F.k = F.k * F.k + F.k * F.k := by ring
    have hij := mul_add_lt_mul hi hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by simp [length_mkOneHot, length_mkTable]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, length_mkOneHot,
      length_mkTable]
    rw [show 3 + 3 * F.n + 2 * F.k * F.k + i * F.k + j -
        (3 + F.n + F.n + F.n + F.k * F.k + F.k * F.k) = i * F.k + j by omega]
    simp [getElem?_mkTable F.k t3 hi hj]

private theorem hasTable_unique {c : List Bool} {off k : ℕ} {f g : Fin k → Fin k}
    (hf : HasTable c off k f) (hg : HasTable c off k g) : f = g := by
  funext i
  exact hasOneHot_unique (fun j hj => hf i.val i.isLt j hj) (fun j hj => hg i.val i.isLt j hj)

/-! ### Correctness of Savitch reachability for `fdfaSaturatedᶜ` -/

private theorem savitch_satEdge_iff (F : FinFDFA) :
    savitch (satEdge (satPar F)) (satWidth F.n F.k) (satDepth F.n F.k)
      (satSrc F.n F.k) (satDst F.n F.k) = true ↔ ¬ F.toFDFA.IsSaturated := by
  set p := satPar F
  set W := satWidth F.n F.k
  set D := satDepth F.n F.k
  set R : List Bool → List Bool → Prop := fun a b =>
    a.length = W ∧ b.length = W ∧ satEdge p a b = true
  rw [savitch_iff (length_satSrc F.n F.k) (length_satDst F.n F.k)]
  constructor
  · intro hwalk
    let Inv (c : List Bool) : Prop :=
      (c.getD 0 false = false ∧ c.getD 1 false = false ∧ AllZero c 0 W) ∨
      (c.getD 0 false = false ∧ c.getD 1 false = false ∧ c.getD 2 false = false ∧
        AllZero c (3 + F.n) (2 * F.n + 3 * F.k * F.k) ∧
        ∃ (cur : Fin F.n), HasOneHot c 3 F.n cur ∧ ∃ u, F.toFDFA.leading.mtr F.initQ u = cur) ∨
      (c.getD 0 false = false ∧ c.getD 1 false = true ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 : Fin F.k → Fin F.k),
          HasOneHot c 3 F.n cur ∧ HasOneHot c (3 + F.n) F.n q ∧
          HasOneHot c (3 + 2 * F.n) F.n q' ∧
          HasTable c (3 + 3 * F.n) F.k t1 ∧ HasTable c (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable c (3 + 3 * F.n + 2 * F.k * F.k) F.k id ∧
          ∃ (u v' : List (Fin F.alpha)),
            F.toFDFA.leading.mtr F.initQ u = q ∧ F.toFDFA.leading.mtr q v' = cur ∧
            (c.getD 2 false = true → v' ≠ []) ∧
            (∀ s, t1 s = (F.toFDFA.progress q).mtr s v') ∧
            (∀ s, t2 s = (F.toFDFA.progress q').mtr s v')) ∨
      (c.getD 0 false = true ∧ c.getD 1 false = false ∧
        ∃ (cur q q' : Fin F.n) (t1 t2 t3 : Fin F.k → Fin F.k),
          HasOneHot c 3 F.n cur ∧ HasOneHot c (3 + F.n) F.n q ∧
          HasOneHot c (3 + 2 * F.n) F.n q' ∧
          HasTable c (3 + 3 * F.n) F.k t1 ∧ HasTable c (3 + 3 * F.n + F.k * F.k) F.k t2 ∧
          HasTable c (3 + 3 * F.n + 2 * F.k * F.k) F.k t3 ∧
          ∃ (u v' v'' : List (Fin F.alpha)),
            F.toFDFA.leading.mtr F.initQ u = q ∧ F.toFDFA.leading.mtr q v' = q' ∧
            F.toFDFA.leading.mtr q' v'' = cur ∧
            (c.getD 2 false = true → v' ++ v'' ≠ []) ∧
            (∀ s, t1 s = (F.toFDFA.progress q).mtr s (v' ++ v'')) ∧
            (∀ s, t2 s = (F.toFDFA.progress q').mtr s v') ∧
            (∀ s, t3 s = (F.toFDFA.progress q').mtr s v'')) ∨
      (c.getD 0 false = true ∧ c.getD 1 false = true ∧ ¬ F.toFDFA.IsSaturated)
    have hinv : ∀ c, Relation.ReflTransGen R (satSrc F.n F.k) c → Inv c := by
      intro c hc
      induction hc with
      | refl =>
        exact Or.inl ⟨getD_satSrc F.n F.k 0, getD_satSrc F.n F.k 1,
          fun i _ => getD_satSrc F.n F.k (0 + i)⟩
      | @tail a b _ hab iha =>
        have hedge := (satEdge_eq_true_iff F a b).mp hab.2.2
        rcases hedge with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · -- Edge 1: src → Phase 0 (initQ)
          obtain ⟨_, hb0, hb1, hb2, hoh, hbr⟩ := h1
          exact Or.inr (Or.inl ⟨hb0, hb1, hb2, hbr, F.initQ, hoh, [], FLTS.mtr_nil_eq⟩)
        · -- Edge 2: Phase 0 → Phase 0
          obtain ⟨ha0, ha1, _, _, hb0, hb1, hb2, hbr, cur, c, hcur, hcur_b⟩ := h2
          rcases iha with ⟨_, _, haz⟩ | ⟨_, _, _, _, cur', hcur', u, hu⟩ | ⟨_, h1, _⟩ |
              ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · have hfalse := haz (3 + cur.val)
              (by simp only [W, satWidth_eq_closed]; have := cur.isLt; omega)
            have htrue := hcur cur.val cur.isLt
            simp only [Nat.zero_add] at hfalse
            rw [hfalse] at htrue; simp at htrue
          · have hce := hasOneHot_unique hcur hcur'
            subst hce
            refine Or.inr (Or.inl ⟨hb0, hb1, hb2, hbr, F.trQ cur c, hcur_b, u ++ [c], ?_⟩)
            rw [FLTS.mtr_append_eq, hu]; rfl
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
        · -- Edge 3: Phase 0 → Phase 1
          obtain ⟨ha0, ha1, _, _, hb0, hb1, hb2, ht1, ht2, ht3, cur, q', hcur, hcb, hqb, hq'⟩ := h3
          rcases iha with ⟨_, _, haz⟩ | ⟨_, _, _, _, cur', hcur', u, hu⟩ | ⟨_, h1, _⟩ |
              ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · have hfalse := haz (3 + cur.val)
              (by simp only [W, satWidth_eq_closed]; have := cur.isLt; omega)
            have htrue := hcur cur.val cur.isLt
            simp only [Nat.zero_add] at hfalse
            rw [hfalse] at htrue; simp at htrue
          · have hce := hasOneHot_unique hcur hcur'
            subst hce
            exact Or.inr (Or.inr (Or.inl ⟨hb0, hb1, cur, cur, q', id, id, hcb, hqb, hq',
              ht1, ht2, ht3, u, [], hu, FLTS.mtr_nil_eq,
              fun hf => absurd (hb2.symm.trans hf) (by decide),
              fun _ => FLTS.mtr_nil_eq.symm, fun _ => FLTS.mtr_nil_eq.symm⟩))
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
        · -- Edge 4: Phase 1 → Phase 1
          obtain ⟨ha0, ha1, hb0, hb1, hb2, heqQQ', heqT3, cur', q1, q2, t1', t2', _, c,
            hcur', hq1, hq2, ht1', ht2', _, hcur_b, ht1_b, ht2_b⟩ := h4
          rcases iha with ⟨_, h1, _⟩ | ⟨_, h1, _, _, _⟩ |
              ⟨_, _, cur, q, q', t1, t2, hcur, hq, hq', ht1, ht2, ht3, u, v', hu, hv',
                _, ht1e, ht2e⟩ |
              ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · have e1 := hasOneHot_unique hcur' hcur
            have e2 := hasOneHot_unique hq1 hq
            have e3 := hasOneHot_unique hq2 hq'
            have e4 := hasTable_unique ht1' ht1
            have e5 := hasTable_unique ht2' ht2
            subst e1 e2 e3 e4 e5
            have hq_b : HasOneHot b (3 + F.n) F.n q1 := fun i hi =>
              (heqQQ' i (by omega)).symm.trans (hq1 i hi)
            have hq'_b : HasOneHot b (3 + 2 * F.n) F.n q2 := fun i hi => by
              have h := heqQQ' (F.n + i) (by omega)
              rw [show 3 + F.n + (F.n + i) = 3 + 2 * F.n + i by omega] at h
              exact h.symm.trans (hq2 i hi)
            have ht3_b : HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k id := fun i hi j hj => by
              have hij := mul_add_lt_mul hi hj
              have h := heqT3 (i * F.k + j) hij
              rw [show 3 + 3 * F.n + 2 * F.k * F.k + (i * F.k + j) =
                3 + 3 * F.n + 2 * F.k * F.k + i * F.k + j by omega] at h
              exact h.symm.trans (ht3 i hi j hj)
            exact Or.inr (Or.inr (Or.inl ⟨hb0, hb1, F.trQ cur' c, q1, q2,
              fun s => F.trP q1 (t1' s) c, fun s => F.trP q2 (t2' s) c,
              hcur_b, hq_b, hq'_b, ht1_b, ht2_b, ht3_b, u, v' ++ [c], hu,
              by rw [FLTS.mtr_append_eq, hv']; rfl, fun _ => by simp,
              fun s => by rw [FLTS.mtr_append_eq, ← ht1e s]; rfl,
              fun s => by rw [FLTS.mtr_append_eq, ← ht2e s]; rfl⟩))
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
        · -- Edge 5: Phase 1 → Phase 2
          obtain ⟨ha0, ha1, hb0, hb1, hb2, heqAll, cur', q1, _, _, _, hcur', _, hq2, _, _, _⟩ := h5
          rcases iha with ⟨_, h1, _⟩ | ⟨_, h1, _, _, _⟩ |
              ⟨_, _, cur, q, q', t1, t2, hcur, hq, hq', ht1, ht2, ht3, u, v', hu, hv',
                hfl, ht1e, ht2e⟩ |
              ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · rw [ha1] at h1; exact absurd h1 (by decide)
          · have e1 := hasOneHot_unique hcur' hcur
            have e2 := hasOneHot_unique hq2 hq'
            subst e1 e2
            have h2k : 2 * F.k * F.k = F.k * F.k + F.k * F.k := by ring
            have h3k : 3 * F.k * F.k = F.k * F.k + F.k * F.k + F.k * F.k := by ring
            have hcur_b : HasOneHot b 3 F.n cur' := fun i hi =>
              (heqAll i (by omega)).symm.trans (hcur' i hi)
            have hq_b : HasOneHot b (3 + F.n) F.n q := fun i hi => by
              have h := heqAll (F.n + i) (by omega)
              rw [show 3 + (F.n + i) = 3 + F.n + i by omega] at h
              exact h.symm.trans (hq i hi)
            have hq'_b : HasOneHot b (3 + 2 * F.n) F.n cur' := fun i hi => by
              have h := heqAll (2 * F.n + i) (by omega)
              rw [show 3 + (2 * F.n + i) = 3 + 2 * F.n + i by omega] at h
              exact h.symm.trans (hq' i hi)
            have ht1_b : HasTable b (3 + 3 * F.n) F.k t1 := fun i hi j hj => by
              have hij := mul_add_lt_mul hi hj
              have h := heqAll (3 * F.n + (i * F.k + j)) (by omega)
              rw [show 3 + (3 * F.n + (i * F.k + j)) = 3 + 3 * F.n + i * F.k + j by omega] at h
              exact h.symm.trans (ht1 i hi j hj)
            have ht2_b : HasTable b (3 + 3 * F.n + F.k * F.k) F.k t2 := fun i hi j hj => by
              have hij := mul_add_lt_mul hi hj
              have h := heqAll (3 * F.n + F.k * F.k + (i * F.k + j)) (by omega)
              rw [show 3 + (3 * F.n + F.k * F.k + (i * F.k + j)) =
                3 + 3 * F.n + F.k * F.k + i * F.k + j by omega] at h
              exact h.symm.trans (ht2 i hi j hj)
            have ht3_b : HasTable b (3 + 3 * F.n + 2 * F.k * F.k) F.k id := fun i hi j hj => by
              have hij := mul_add_lt_mul hi hj
              have h := heqAll (3 * F.n + 2 * F.k * F.k + (i * F.k + j)) (by omega)
              rw [show 3 + (3 * F.n + 2 * F.k * F.k + (i * F.k + j)) =
                3 + 3 * F.n + 2 * F.k * F.k + i * F.k + j by omega] at h
              exact h.symm.trans (ht3 i hi j hj)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, hb1, cur', q, cur', t1, t2, id,
              hcur_b, hq_b, hq'_b, ht1_b, ht2_b, ht3_b, u, v', [], hu, hv', FLTS.mtr_nil_eq,
              fun hf => by simpa using hfl (hb2.symm.trans hf),
              fun s => by simpa using ht1e s, ht2e, fun _ => FLTS.mtr_nil_eq.symm⟩)))
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
        · -- Edge 6: Phase 2 → Phase 2
          obtain ⟨ha0, ha1, hb0, hb1, hb2, heqQQ', heqT2, cur', q1, q2, t1', _, t3', c,
            hcur', hq1, hq2, ht1', _, ht3', hcur_b, ht1_b, ht3_b⟩ := h6
          rcases iha with ⟨h0, _, _⟩ | ⟨h0, _, _, _, _⟩ | ⟨h0, _, _⟩ |
              ⟨_, _, cur, q, q', t1, t2, t3, hcur, hq, hq', ht1, ht2, ht3,
                u, v', v'', hu, hv', hv'', _, ht1e, ht2e, ht3e⟩ | ⟨_, h1, _⟩
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · have e1 := hasOneHot_unique hcur' hcur
            have e2 := hasOneHot_unique hq1 hq
            have e3 := hasOneHot_unique hq2 hq'
            have e4 := hasTable_unique ht1' ht1
            have e5 := hasTable_unique ht3' ht3
            subst e1 e2 e3 e4 e5
            have hq_b : HasOneHot b (3 + F.n) F.n q1 := fun i hi =>
              (heqQQ' i (by omega)).symm.trans (hq1 i hi)
            have hq'_b : HasOneHot b (3 + 2 * F.n) F.n q2 := fun i hi => by
              have h := heqQQ' (F.n + i) (by omega)
              rw [show 3 + F.n + (F.n + i) = 3 + 2 * F.n + i by omega] at h
              exact h.symm.trans (hq2 i hi)
            have ht2_b : HasTable b (3 + 3 * F.n + F.k * F.k) F.k t2 := fun i hi j hj => by
              have hij := mul_add_lt_mul hi hj
              have h := heqT2 (i * F.k + j) hij
              rw [show 3 + 3 * F.n + F.k * F.k + (i * F.k + j) =
                3 + 3 * F.n + F.k * F.k + i * F.k + j by omega] at h
              exact h.symm.trans (ht2 i hi j hj)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, hb1, F.trQ cur' c, q1, q2,
              fun s => F.trP q1 (t1' s) c, t2, fun s => F.trP q2 (t3' s) c,
              hcur_b, hq_b, hq'_b, ht1_b, ht2_b, ht3_b, u, v', v'' ++ [c],
              hu, hv', by rw [FLTS.mtr_append_eq, hv'']; rfl,
              fun _ => by simp,
              fun s => by rw [← List.append_assoc, FLTS.mtr_append_eq, ← ht1e s]; rfl,
              ht2e, fun s => by rw [FLTS.mtr_append_eq, ← ht3e s]; rfl⟩)))
          · rw [ha1] at h1; exact absurd h1 (by decide)
        · -- Edge 7: Phase 2 → dst
          obtain ⟨ha0, ha1, ha2, hb0, hb1, _, q1, q2, t1', t2', t3', l, r,
            hcur', hq1, hq2, ht1', ht2', ht3', hl1, hlk, hacc, hr1, hrk, hrej⟩ := h7
          rcases iha with ⟨h0, _, _⟩ | ⟨h0, _, _, _, _⟩ | ⟨h0, _, _⟩ |
              ⟨_, _, cur, q, q', t1, t2, t3, hcur, hq, hq', ht1, ht2, ht3,
                u, v', v'', hu, hv', hv'', hfl, ht1e, ht2e, ht3e⟩ | ⟨_, h1, _⟩
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · rw [ha0] at h0; exact absurd h0 (by decide)
          · have e0 := hasOneHot_unique hcur' hcur
            have e1 := hasOneHot_unique hq1 hq
            have e2 := hasOneHot_unique hq2 hq'
            have e3 := hasTable_unique ht1' ht1
            have e4 := hasTable_unique ht2' ht2
            have e5 := hasTable_unique ht3' ht3
            subst e0 e1 e2 e3 e4 e5
            have ht1_fn : t1' = fun s => (F.toFDFA.progress q1).mtr s (v' ++ v'') := funext ht1e
            have ht23_fn : t2' ∘ t3' = fun s => (F.toFDFA.progress q2).mtr s (v'' ++ v') := by
              funext s
              simp only [Function.comp_apply, ht2e, ht3e, FLTS.mtr_append_eq]
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hb0, hb1, ?_⟩)))
            rw [FDFA.not_isSaturated_iff_cycle]
            obtain ⟨u', hu'len, hu'mtr⟩ := FDFA.exists_short_mtr F.toFDFA.leading.toFLTS hu
            refine ⟨q1, q2, u', v', v'', l, r, hu'len, hfl ha2, hl1, by simpa using hlk,
              hr1, by simpa using hrk, hu'mtr, hv', hv'', ?_, ?_⟩
            · change F.accP q1 ((F.toFDFA.progress q1).mtr (F.initP q1)
                (repeatWord (v' ++ v'') l)) = true
              rw [mtr_repeatWord, ← ht1_fn]
              exact hacc
            · change F.accP q2 ((F.toFDFA.progress q2).mtr (F.initP q2)
                (repeatWord (v'' ++ v') r)) ≠ true
              rw [mtr_repeatWord, ← ht23_fn, hrej]
              decide
          · rw [ha1] at h1; exact absurd h1 (by decide)
    have hdst := hinv (satDst F.n F.k) hwalk.reflTransGen
    have hd0 := getD_satDst_zero F.n F.k
    have hd1 := getD_satDst_one F.n F.k
    rcases hdst with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, hnsat⟩
    · rw [hd0] at h0; exact absurd h0 (by decide)
    · rw [hd0] at h0; exact absurd h0 (by decide)
    · rw [hd0] at h0; exact absurd h0 (by decide)
    · rw [hd1] at h1; exact absurd h1 (by decide)
    · exact hnsat
  · -- Completeness: ¬ F.toFDFA.IsSaturated → walk of length ≤ 2 ^ D from satSrc to satDst
    intro hnsat
    obtain ⟨q, q', u, v', v'', l, r, hulen, hv'len, hv''len, hv_ne, hl1, hlk, hr1, hrk,
      hu, hqv', hq'v'', hacc1, hacc2⟩ := (not_isSaturated_iff_short_cycle F).mp hnsat
    have hstep0 : R (satSrc F.n F.k) (mkPhase0 F F.initQ) := by
      refine ⟨length_satSrc F.n F.k, length_mkPhase0 F F.initQ, (satEdge_eq_true_iff F _ _).mpr ?_⟩
      obtain ⟨h0, h1, h2, hoh, haz⟩ := mkPhase0_spec F F.initQ
      exact Or.inl ⟨fun i _ => getD_satSrc F.n F.k (0 + i), h0, h1, h2, hoh, haz⟩
    have hwalk0 : ∀ (w : List (Fin F.alpha)) (s : Fin F.n),
        Relation.RelatesWithinSteps R (mkPhase0 F s) (mkPhase0 F (F.toFDFA.leading.mtr s w))
          w.length := by
      intro w
      induction w with
      | nil => intro s; simp only [FLTS.mtr_nil_eq, List.length_nil]; exact .refl _
      | cons a w ih =>
        intro s
        have hedge : R (mkPhase0 F s) (mkPhase0 F (F.trQ s a)) := by
          refine ⟨length_mkPhase0 F s, length_mkPhase0 F (F.trQ s a),
            (satEdge_eq_true_iff F _ _).mpr ?_⟩
          obtain ⟨h0a, h1a, h2a, hoha, haza⟩ := mkPhase0_spec F s
          obtain ⟨h0b, h1b, h2b, hohb, hazb⟩ := mkPhase0_spec F (F.trQ s a)
          exact Or.inr (Or.inl ⟨h0a, h1a, h2a, haza, h0b, h1b, h2b, hazb, s, a, hoha, hohb⟩)
        have hstep : Relation.RelatesWithinSteps R (mkPhase0 F s) (mkPhase0 F (F.trQ s a)) 1 :=
          Relation.RelatesWithinSteps.one_iff.mpr (.single hedge)
        have hcomb := hstep.trans (ih (F.trQ s a))
        have hmtr : F.toFDFA.leading.mtr s (a :: w) = F.toFDFA.leading.mtr (F.trQ s a) w := by
          rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        rw [hmtr]
        simpa [Nat.add_comm] using hcomb
    have hstep01 : R (mkPhase0 F q) (mkPhase1 F false q q q' id id) := by
      refine ⟨length_mkPhase0 F q, length_mkPhase1 F false q q q' id id,
        (satEdge_eq_true_iff F _ _).mpr ?_⟩
      obtain ⟨h0a, h1a, h2a, hoha, haza⟩ := mkPhase0_spec F q
      obtain ⟨h0b, h1b, h2b, hcb, hqb, hq'b, ht1b, ht2b, ht3b⟩ :=
        mkPhase_cfg_spec F false true false q q q' id id id
      exact Or.inr (Or.inr (Or.inl ⟨h0a, h1a, h2a, haza, h0b, h1b, h2b, ht1b, ht2b, ht3b,
        q, q', hoha, hcb, hqb, hq'b⟩))
    have hwalk1 : ∀ (w : List (Fin F.alpha)) (flag : Bool) (cur : Fin F.n)
        (t1 t2 : Fin F.k → Fin F.k),
        Relation.RelatesWithinSteps R (mkPhase1 F flag cur q q' t1 t2)
          (mkPhase1 F (flag || !w.isEmpty) (F.toFDFA.leading.mtr cur w) q q'
            (fun s => (F.toFDFA.progress q).mtr (t1 s) w)
            (fun s => (F.toFDFA.progress q').mtr (t2 s) w))
          w.length := by
      intro w
      induction w with
      | nil =>
        intro flag cur t1 t2
        simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false, FLTS.mtr_nil_eq, List.length_nil]
        exact .refl _
      | cons a w ih =>
        intro flag cur t1 t2
        set t1' : Fin F.k → Fin F.k := fun s => F.trP q (t1 s) a
        set t2' : Fin F.k → Fin F.k := fun s => F.trP q' (t2 s) a
        have hedge : R (mkPhase1 F flag cur q q' t1 t2)
            (mkPhase1 F true (F.trQ cur a) q q' t1' t2') := by
          refine ⟨length_mkPhase1 .., length_mkPhase1 .., (satEdge_eq_true_iff F _ _).mpr ?_⟩
          obtain ⟨h0a, h1a, _, hca, hqa, hq'a, ht1a, ht2a, ht3a⟩ :=
            mkPhase_cfg_spec F false true flag cur q q' t1 t2 id
          obtain ⟨h0b, h1b, h2b, hcb, hqb, hq'b, ht1b, ht2b, ht3b⟩ :=
            mkPhase_cfg_spec F false true true (F.trQ cur a) q q' t1' t2' id
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h0a, h1a, h0b, h1b, h2b, fun i hi => ?_,
            fun i hi => ?_, cur, q, q', t1, t2, id, a, hca, hqa, hq'a, ht1a, ht2a, ht3a,
            hcb, ht1b, ht2b⟩)))
          · by_cases hlt : i < F.n
            · exact (hqa i hlt).trans (hqb i hlt).symm
            · have hi' : i - F.n < F.n := by omega
              have hadd : 3 + F.n + i = 3 + 2 * F.n + (i - F.n) := by omega
              rw [hadd]; exact (hq'a (i - F.n) hi').trans (hq'b (i - F.n) hi').symm
          · have hdi : i / F.k < F.k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hmi : i % F.k < F.k := Nat.mod_lt _ F.hk
            have hdm : i / F.k * F.k + i % F.k = i := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod i F.k
            rw [← hdm, ← Nat.add_assoc]
            exact (ht3a (i / F.k) hdi (i % F.k) hmi).trans
              (ht3b (i / F.k) hdi (i % F.k) hmi).symm
        have hstep : Relation.RelatesWithinSteps R (mkPhase1 F flag cur q q' t1 t2)
            (mkPhase1 F true (F.trQ cur a) q q' t1' t2') 1 :=
          Relation.RelatesWithinSteps.one_iff.mpr (.single hedge)
        have hcomb := hstep.trans (ih true (F.trQ cur a) t1' t2')
        have hmtr : F.toFDFA.leading.mtr cur (a :: w) = F.toFDFA.leading.mtr (F.trQ cur a) w := by
          rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        have hfn1 : (fun s => (F.toFDFA.progress q).mtr (t1 s) (a :: w)) =
            (fun s => (F.toFDFA.progress q).mtr (t1' s) w) := by
          funext s; rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        have hfn2 : (fun s => (F.toFDFA.progress q').mtr (t2 s) (a :: w)) =
            (fun s => (F.toFDFA.progress q').mtr (t2' s) w) := by
          funext s; rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        rw [hmtr, hfn1, hfn2]
        simpa [Nat.add_comm] using hcomb
    set fl1 := !v'.isEmpty
    set t1_v' : Fin F.k → Fin F.k := fun s => (F.toFDFA.progress q).mtr s v'
    set t2_v' : Fin F.k → Fin F.k := fun s => (F.toFDFA.progress q').mtr s v'
    have hstep12 : R (mkPhase1 F fl1 q' q q' t1_v' t2_v')
        (mkPhase2 F fl1 q' q q' t1_v' t2_v' id) := by
      refine ⟨length_mkPhase1 .., length_mkPhase2 .., (satEdge_eq_true_iff F _ _).mpr ?_⟩
      obtain ⟨h0a, h1a, h2a, hca, hqa, hq'a, ht1a, ht2a, ht3a⟩ :=
        mkPhase_cfg_spec F false true fl1 q' q q' t1_v' t2_v' id
      obtain ⟨h0b, h1b, h2b, _, _, _, _, _, _⟩ :=
        mkPhase_cfg_spec F true false fl1 q' q q' t1_v' t2_v' id
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0a, h1a, h0b, h1b, h2b.trans h2a.symm,
        fun i hi => ?_, q', q, t1_v', t2_v', id, hca, hqa, hq'a, ht1a, ht2a, ht3a⟩))))
      change ([false, true, fl1] ++ _).getD (3 + i) false =
        ([true, false, fl1] ++ _).getD (3 + i) false
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp : ([false, true, fl1] : List Bool).length ≤ 3 + i),
        List.getElem?_append_right (by simp : ([true, false, fl1] : List Bool).length ≤ 3 + i)]
      rfl
    have hwalk2 : ∀ (w : List (Fin F.alpha)) (flag : Bool) (cur : Fin F.n)
        (t1 t2 t3 : Fin F.k → Fin F.k),
        Relation.RelatesWithinSteps R (mkPhase2 F flag cur q q' t1 t2 t3)
          (mkPhase2 F (flag || !w.isEmpty) (F.toFDFA.leading.mtr cur w) q q'
            (fun s => (F.toFDFA.progress q).mtr (t1 s) w)
            t2
            (fun s => (F.toFDFA.progress q').mtr (t3 s) w))
          w.length := by
      intro w
      induction w with
      | nil =>
        intro flag cur t1 t2 t3
        simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false, FLTS.mtr_nil_eq, List.length_nil]
        exact .refl _
      | cons a w ih =>
        intro flag cur t1 t2 t3
        set t1' : Fin F.k → Fin F.k := fun s => F.trP q (t1 s) a
        set t3' : Fin F.k → Fin F.k := fun s => F.trP q' (t3 s) a
        have hedge : R (mkPhase2 F flag cur q q' t1 t2 t3)
            (mkPhase2 F true (F.trQ cur a) q q' t1' t2 t3') := by
          refine ⟨length_mkPhase2 .., length_mkPhase2 .., (satEdge_eq_true_iff F _ _).mpr ?_⟩
          obtain ⟨h0a, h1a, _, hca, hqa, hq'a, ht1a, ht2a, ht3a⟩ :=
            mkPhase_cfg_spec F true false flag cur q q' t1 t2 t3
          obtain ⟨h0b, h1b, h2b, hcb, hqb, hq'b, ht1b, ht2b, ht3b⟩ :=
            mkPhase_cfg_spec F true false true (F.trQ cur a) q q' t1' t2 t3'
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0a, h1a, h0b, h1b, h2b,
            fun i hi => ?_, fun i hi => ?_, cur, q, q', t1, t2, t3, a, hca, hqa, hq'a,
            ht1a, ht2a, ht3a, hcb, ht1b, ht3b⟩)))))
          · by_cases hlt : i < F.n
            · exact (hqa i hlt).trans (hqb i hlt).symm
            · have hi' : i - F.n < F.n := by omega
              have hadd : 3 + F.n + i = 3 + 2 * F.n + (i - F.n) := by omega
              rw [hadd]; exact (hq'a (i - F.n) hi').trans (hq'b (i - F.n) hi').symm
          · have hdi : i / F.k < F.k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            have hmi : i % F.k < F.k := Nat.mod_lt _ F.hk
            have hdm : i / F.k * F.k + i % F.k = i := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod i F.k
            rw [← hdm, ← Nat.add_assoc]
            exact (ht2a (i / F.k) hdi (i % F.k) hmi).trans
              (ht2b (i / F.k) hdi (i % F.k) hmi).symm
        have hstep : Relation.RelatesWithinSteps R (mkPhase2 F flag cur q q' t1 t2 t3)
            (mkPhase2 F true (F.trQ cur a) q q' t1' t2 t3') 1 :=
          Relation.RelatesWithinSteps.one_iff.mpr (.single hedge)
        have hcomb := hstep.trans (ih true (F.trQ cur a) t1' t2 t3')
        have hmtr : F.toFDFA.leading.mtr cur (a :: w) = F.toFDFA.leading.mtr (F.trQ cur a) w := by
          rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        have hfn1 : (fun s => (F.toFDFA.progress q).mtr (t1 s) (a :: w)) =
            (fun s => (F.toFDFA.progress q).mtr (t1' s) w) := by
          funext s; rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        have hfn3 : (fun s => (F.toFDFA.progress q').mtr (t3 s) (a :: w)) =
            (fun s => (F.toFDFA.progress q').mtr (t3' s) w) := by
          funext s; rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; rfl
        rw [hmtr, hfn1, hfn3]
        simpa [Nat.add_comm] using hcomb
    have hfl_true : (fl1 || !v''.isEmpty) = true := by
      cases v' <;> cases v'' <;> simp [fl1] at hv_ne ⊢
    set t1_fin : Fin F.k → Fin F.k := fun s => (F.toFDFA.progress q).mtr (t1_v' s) v''
    set t3_fin : Fin F.k → Fin F.k := fun s => (F.toFDFA.progress q').mtr s v''
    have hstep23 : R (mkPhase2 F true q q q' t1_fin t2_v' t3_fin) (satDst F.n F.k) := by
      refine ⟨length_mkPhase2 .., length_satDst F.n F.k, (satEdge_eq_true_iff F _ _).mpr ?_⟩
      obtain ⟨h0a, h1a, h2a, hca, hqa, hq'a, ht1a, ht2a, ht3a⟩ :=
        mkPhase_cfg_spec F true false true q q q' t1_fin t2_v' t3_fin
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0a, h1a, h2a,
        getD_satDst_zero F.n F.k, getD_satDst_one F.n F.k, fun i _ => getD_satDst_add_two F.n F.k i,
        q, q', t1_fin, t2_v', t3_fin, l, r, hca, hqa, hq'a, ht1a, ht2a, ht3a,
        hl1, hlk, ?_, hr1, hrk, ?_⟩)))))
      · have hfn : t1_fin = fun s => (F.toFDFA.progress q).mtr s (v' ++ v'') := by
          funext s; simp only [t1_fin, t1_v', FLTS.mtr_append_eq]
        rw [hfn, ← mtr_repeatWord]
        exact hacc1
      · have hfn : t2_v' ∘ t3_fin = fun s => (F.toFDFA.progress q').mtr s (v'' ++ v') := by
          funext s; simp only [Function.comp_apply, t2_v', t3_fin, FLTS.mtr_append_eq]
        rw [hfn, ← mtr_repeatWord]
        exact hacc2
    have h0 := Relation.RelatesWithinSteps.one_iff.mpr (.single hstep0)
    have hw0 : Relation.RelatesWithinSteps R (mkPhase0 F F.initQ) (mkPhase0 F q) u.length := by
      simpa [hu] using hwalk0 u F.initQ
    have h01 := Relation.RelatesWithinSteps.one_iff.mpr (.single hstep01)
    have hw1 : Relation.RelatesWithinSteps R (mkPhase1 F false q q q' id id)
        (mkPhase1 F fl1 q' q q' t1_v' t2_v') v'.length := by
      simpa [fl1, hqv', t1_v', t2_v'] using hwalk1 v' false q id id
    have h12 := Relation.RelatesWithinSteps.one_iff.mpr (.single hstep12)
    have hw2 : Relation.RelatesWithinSteps R (mkPhase2 F fl1 q' q q' t1_v' t2_v' id)
        (mkPhase2 F true q q q' t1_fin t2_v' t3_fin) v''.length := by
      simpa [hfl_true, hq'v'', t1_fin, t3_fin] using hwalk2 v'' fl1 q' t1_v' t2_v' id
    have h23 := Relation.RelatesWithinSteps.one_iff.mpr (.single hstep23)
    have htotal := ((((((h0.trans hw0).trans h01).trans hw1).trans h12).trans hw2).trans h23)
    refine htotal.mono ?_
    have hn_pow : F.n ≤ 2 ^ F.n := le_of_lt Nat.lt_two_pow_self
    have hk_pow : F.k ^ (2 * F.k) ≤ 2 ^ (2 * F.k * F.k) := by
      calc F.k ^ (2 * F.k) ≤ (2 ^ F.k) ^ (2 * F.k) :=
            Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) (2 * F.k)
        _ = 2 ^ (F.k * (2 * F.k)) := (Nat.pow_mul 2 F.k (2 * F.k)).symm
        _ = 2 ^ (2 * F.k * F.k) := by ring_nf
    have hprod : F.n * F.k ^ (2 * F.k) ≤ 2 ^ (F.n + 2 * F.k * F.k) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul hn_pow hk_pow
    have hpow4 : 2 ^ D = 16 * 2 ^ (F.n + 2 * F.k * F.k) := by
      simp only [D, satDepth_eq_closed, Nat.pow_add]
    have hge1 : 1 ≤ 2 ^ (F.n + 2 * F.k * F.k) := Nat.one_le_two_pow
    have hle1 : 2 ^ F.n ≤ 2 ^ (F.n + 2 * F.k * F.k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ### Theorem 4 (`thm:SaturationIsInPspace`, `main.tex:483-500`) -/

/-- **Theorem 4 (`thm:SaturationIsInPspace`, `main.tex:483-500`)**:
Deciding whether a concrete finite FDFA is saturated belongs to `PSPACE`. -/
public theorem fdfaSaturated_mem_PSPACE :
    fdfaSaturated ∈ Cslib.Complexity.PSPACE encFinFDFA := by
  obtain ⟨t, s, hs, hcomp⟩ := exists_polyBounded_space_savitch
    computableInPolyTime_satEdge computableInPolyTime_satArgs
    (fun F => length_satSrc F.n F.k) (fun F => length_satDst F.n F.k)
  have hcompl : fdfaSaturatedᶜ ∈ Cslib.Complexity.PSPACE encFinFDFA :=
    mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun F => by
      simp only [fdfaSaturated, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact (savitch_satEdge_iff F).symm
  simpa only [compl_compl] using compl_mem_PSPACE hcompl

end

end Papers.arxiv_1612_08154
