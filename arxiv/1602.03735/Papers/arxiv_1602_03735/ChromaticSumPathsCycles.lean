module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Saptarshi Bej, "Coloring Sums of
   Extensions of Certain Graphs", arXiv:1602.03735 (v1), https://arxiv.org/abs/1602.03735.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_03735.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import PaperLib.Combinatorics.SimpleGraph.Brooks

/-!
# Chromatic Sums of Paths, Cycles, and Their Complete Degree-Extensions

This module formalizes Section 3.1 of `main.tex`
(`arXiv:1602.03735v1`): exact formulas for $\chi'$, $\chi^+$, `extMinChromaticSum`, and
`extMaxChromaticSum` on paths `pathGraph n` (Theorems 3.1 and 3.3) and cycles `cycleGraph n`
(Theorems 3.2 and 3.4), proved directly under standard Lean axioms.

In particular, Theorem 3.2(ii) (`main.tex:127-128`, Lean prefix `thm3_4_*`) claims
$\chi^+(C_n) = 5n/2$ for even $n$, whereas every $2$-coloring of an even cycle $C_n$ ($n \ge 2$)
yields $\chi^+(C_n) = 3n/2$ (`thm3_4_even_counterexample_cycle4`, repaired in
`maxChromaticSum_cycleGraph_of_even`). Likewise, Theorem 3.4(ii) (`main.tex:160-161, 172`, Lean
prefix `thm3_8_*`) claims $\chi^+(C^x_{n,c}) = 5n/2 - 1$ when $t = n/2$ is even ($n \ge 6$),
using an invalid coloring with $v_1, v_n$ sharing $c_3$; any $3$-chromatic complete extension of
$C_{2t}$ ($t \ge 3$) has independence number at most $t - 1$, giving
$\chi^+(C^x_{n,c}) = 5n/2 - 3$ (`thm3_8_even_t_counterexample_cycle8` and
`extMaxChromaticSum_cycleGraph_of_even`).
-/

namespace Papers.arxiv_1602_03735

open SimpleGraph

public section

/-! ### Private Helpers -/

private theorem ite_true_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

private theorem ite_false_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

private def recolorFin {V : Type*} {G : SimpleGraph V} {m n : ℕ} (h : m = n)
    (c : G.Coloring (Fin m)) : G.Coloring (Fin n) :=
  G.recolorOfEquiv (finCongr h) c

private theorem coloringSum_recolorFin {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m n : ℕ} (h : m = n) (c : G.Coloring (Fin m)) :
    coloringSum (recolorFin h c) = coloringSum c := by
  simp only [coloringSum_def, recolorFin, SimpleGraph.coe_recolorOfEquiv]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private def colorClassCard {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun v : V ↦ c v = i).card

private theorem colorClass_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) (i : Fin k) :
    G.IsIndepSet ((Finset.univ.filter fun v : V ↦ c v = i : Finset V) : Set V) := by
  intro v hv w hw _ hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
  exact c.valid hadj (hv.trans hw.symm)

private theorem sum_colorClassCard_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) :
    colorClassCard c 0 + colorClassCard c 1 + colorClassCard c 2 = Fintype.card V := by
  classical
  have hsum : ∑ i : Fin 3, (Finset.univ.filter fun v : V ↦ c v = i).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · exact fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hab (h₁.symm.trans h₂)
  rw [Fin.sum_univ_three] at hsum; simpa [colorClassCard] using hsum

private theorem coloringSum_three_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) :
    coloringSum c = colorClassCard c 0 + 2 * colorClassCard c 1 + 3 * colorClassCard c 2 := by
  rw [coloringSum_eq_sum_colorClass, Fin.sum_univ_three]; simp [colorClassCard]

private theorem one_le_colorClassCard {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hchi : (k : ℕ∞) ≤ G.chromaticNumber) (c : G.Coloring (Fin k)) (i : Fin k) :
    1 ≤ colorClassCard c i := by
  obtain ⟨v, hv⟩ := (SimpleGraph.le_chromaticNumber_iff_forall_surjective).mp hchi c i
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private theorem card_filter_not_even_fin (n : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ ¬ Even v.val).card = n / 2 := by
  classical
  have h : (Finset.univ : Finset (Fin (n / 2))).card =
      (Finset.univ.filter fun v : Fin n ↦ ¬ Even v.val).card := by
    refine Finset.card_bij (fun j _ ↦ ⟨2 * j.val + 1, by omega⟩) ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd]
      exact ⟨j.val, rfl⟩
    · intro a _ b _ hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd] at hv
      rcases hv with ⟨j, hj⟩; exact ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hj])⟩
  rw [← h, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_even_fin (n : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ Even v.val).card = n - n / 2 := by
  classical
  rw [show (Finset.univ.filter fun v : Fin n ↦ Even v.val) =
      (Finset.univ.filter fun v : Fin n ↦ ¬ Even v.val)ᶜ from by ext v; simp,
    Finset.card_compl, Fintype.card_fin, card_filter_not_even_fin n]

private theorem even_mod_iff_of_even {a n : ℕ} (hn : Even n) : Even (a % n) ↔ Even a := by
  have hdiv : n * (a / n) + a % n = a := Nat.div_add_mod a n
  calc Even (a % n) ↔ Even (n * (a / n) + a % n) := by simp [Nat.even_add, hn.mul_right (a / n)]
    _ ↔ Even a := by rw [hdiv]

private theorem mod_eq_sub_of_lt_two_mul {a n : ℕ} (h1 : n ≤ a) (h2 : a < 2 * n) :
    a % n = a - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private theorem succ_mod_ne {n x y : ℕ} (hy : y < n)
    (h1 : y + 1 ≠ x) (h2 : y + 1 = n → x ≠ 0) : (y + 1) % n ≠ x := by
  by_cases hlt : y + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; exact h1
  · have hn : y + 1 = n := by omega
    rw [hn, Nat.mod_self]; exact Ne.symm (h2 hn)

private theorem cycleGraph_adj_iff_mod {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ u.val = (v.val + 1) % n ∨ v.val = (u.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n]; exact Nat.mod_eq_of_lt (by omega)
  rw [cycleGraph_adj']
  have hiff : ∀ a b : Fin n, (a - b).val = 1 ↔ a.val = (b.val + 1) % n := fun a b ↦
    ⟨fun h ↦ by
      have hadd : a = b + 1 :=
        (sub_add_cancel a b).symm.trans (by rw [Fin.ext (h.trans h1.symm), add_comm])
      rw [hadd, Fin.val_add, h1],
    fun h ↦ by
      have hadd : a = b + 1 := Fin.ext (by rw [Fin.val_add, h1]; exact h)
      have hsub : a - b = 1 := by rw [hadd, add_sub_cancel_left]
      rw [hsub, h1]⟩
  rw [hiff u v, hiff v u]

private theorem isBipartiteWith_even_odd_of {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ {u v : Fin n}, G.Adj u v → (Even u.val ↔ ¬ Even v.val)) :
    G.IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val} where
  disjoint := Set.disjoint_left.mpr fun _ hv ho ↦ (Nat.not_even_iff_odd.mpr ho) hv
  mem_of_adj u v hadj := by
    by_cases hu : Even u.val
    · exact .inl ⟨hu, Nat.not_even_iff_odd.mp ((h hadj).mp hu)⟩
    · exact .inr ⟨Nat.not_even_iff_odd.mp hu, not_not.mp ((h hadj).not.mp hu)⟩

private theorem pathGraph_isBipartiteWith_even_odd (n : ℕ) :
    (pathGraph n).IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val} :=
  isBipartiteWith_even_odd_of fun {u v} hadj ↦ by
    rw [pathGraph_adj] at hadj
    rcases hadj with h | h <;> [rw [← h]; rw [← h]] <;> simp [Nat.even_add_one]

private theorem cycleGraph_isBipartiteWith_even_odd {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (cycleGraph n).IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val} :=
  isBipartiteWith_even_odd_of fun {u v} hadj ↦ by
    rw [cycleGraph_adj_iff_mod hn] at hadj
    rcases hadj with h | h <;> [rw [h]; rw [h]] <;>
      simp [even_mod_iff_of_even heven, Nat.even_add_one]

private theorem coloringSum_bipartite_fin {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    (hconn : G.Connected)
    (hbip : G.IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val})
    (hadj01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (c : G.Coloring (Fin 2)) :
    coloringSum c =
      (n - n / 2) * ((c ⟨0, by omega⟩).val + 1) + (n / 2) * ((c ⟨1, by omega⟩).val + 1) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  have hcol : ∀ v : Fin n,
      ((c v).val + 1) = if Even v.val then ((c v0).val + 1) else ((c v1).val + 1) := fun v ↦ by
    have hiff := coloring_two_eq_iff_mem_of_isBipartiteWith hconn hbip c v v0
    by_cases hv : Even v.val
    · simp [hv, hiff.mpr ⟨fun _ ↦ show Even v0.val by simp [v0], fun _ ↦ hv⟩]
    · have h1 : (c v0).val ≠ (c v1).val := fun h ↦ c.valid hadj01 (Fin.ext h)
      have h2 : (c v).val ≠ (c v0).val := fun h ↦ hv ((hiff.mp (Fin.ext h)).mpr (by simp [v0]))
      have := (c v0).isLt; have := (c v1).isLt; have := (c v).isLt
      simp [hv, show c v = c v1 from Fin.ext (by omega)]
  rw [coloringSum_def, Finset.sum_congr rfl fun v _ ↦ hcol v, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    card_filter_even_fin n, card_filter_not_even_fin n]

private theorem coloringSum_eq_of_bipartite_even {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (heven : Even n) (hconn : G.Connected)
    (hbip : G.IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val})
    (hadj01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) (c : G.Coloring (Fin 2)) :
    coloringSum c = 3 * n / 2 := by
  have hsum := coloringSum_bipartite_fin hn hconn hbip hadj01 c
  have hne : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val := fun h ↦ c.valid hadj01 (Fin.ext h)
  have := (c ⟨0, by omega⟩).isLt; have := (c ⟨1, by omega⟩).isLt
  obtain ⟨k, hk⟩ := heven; have hsub : n - n / 2 = n / 2 := by omega
  rw [hsub, ← Nat.mul_add, show ((c ⟨0, by omega⟩).val + 1) + ((c ⟨1, by omega⟩).val + 1) = 3 by
    omega] at hsum
  rw [hsum]; omega

private theorem two_mul_card_le_and_mem_iff_of_adj_inj {V : Type*} [Fintype V]
    {H : SimpleGraph V} {S : Finset V} (hS : H.IsIndepSet (S : Set V))
    {φ : V → V} (hinj : Function.Injective φ) (hadj : ∀ v, H.Adj v (φ v)) :
    2 * S.card ≤ Fintype.card V ∧ (2 * S.card = Fintype.card V → ∀ v, φ v ∈ S ↔ v ∉ S) := by
  classical
  have hdisj : Disjoint S (S.image φ) := by
    rw [Finset.disjoint_left]; intro x hx hxim
    rcases Finset.mem_image.mp hxim with ⟨y, hy, rfl⟩; exact hS hy hx (hadj y).ne (hadj y)
  have hcard : S.card + (S.image φ).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  rw [Finset.card_image_of_injective S hinj] at hcard
  refine ⟨by omega, fun h2eq v ↦ ?_⟩
  have huniv : S ∪ S.image φ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hinj]; omega
  refine ⟨fun hfv hv ↦ hS hv hfv (hadj v).ne (hadj v), fun hv ↦ ?_⟩
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (φ v)) with h | him
  · exact h
  · rcases Finset.mem_image.mp him with ⟨y, hy, hyEq⟩; exact absurd (hinj hyEq ▸ hy) hv

private theorem two_mul_card_le_of_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsIndepSet (S : Set (Fin n))) :
    2 * S.card ≤ n := by
  have : NeZero n := ⟨by omega⟩
  simpa [Fintype.card_fin] using (two_mul_card_le_and_mem_iff_of_adj_inj hS
    (add_left_injective 1) fun v ↦ (cycleGraph_adj_iff_mod hn).mpr
      (.inr (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]))).1

private theorem two_mul_colorClassCard_le_cycle {n k : ℕ} (hn : 2 ≤ n)
    (c : (cycleGraph n).Coloring (Fin k)) (i : Fin k) : 2 * colorClassCard c i ≤ n :=
  two_mul_card_le_of_isIndepSet_cycleGraph hn (colorClass_isIndepSet c i)

/-! ### Section 3.1: Paths and Cycles (Theorems 3.1 and 3.2) -/

private theorem pathGraph_one_coloringSum
    (c : (pathGraph 1).Coloring (Fin (pathGraph 1).chromaticNumber.toNat)) :
    coloringSum c = 1 := by
  have hbot : pathGraph 1 = ⊥ := by ext u v; fin_cases u; fin_cases v; simp
  have hchi_nat : (pathGraph 1).chromaticNumber.toNat = 1 := by
    simp [SimpleGraph.chromaticNumber_eq_one_iff.mpr ⟨hbot, inferInstance⟩]
  let c' := recolorFin hchi_nat c
  rw [← coloringSum_recolorFin hchi_nat c]
  have h0 : c' 0 = 0 := Subsingleton.elim _ _
  simp [coloringSum_def]

/-- For a single-vertex path, the minimum chromatic sum is `1`. -/
theorem minChromaticSum_pathGraph_one : minChromaticSum (pathGraph 1) = 1 := by
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (pathGraph 1)
  rw [← hc, pathGraph_one_coloringSum c]

/-- For a single-vertex path, the maximum chromatic sum is `1`. -/
theorem maxChromaticSum_pathGraph_one : maxChromaticSum (pathGraph 1) = 1 := by
  obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (pathGraph 1)
  rw [← hc, pathGraph_one_coloringSum c]

/-- For an even-order path of order `n ≥ 2`, the minimum chromatic sum is `3 * n / 2`. -/
theorem minChromaticSum_pathGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    minChromaticSum (pathGraph n) = 3 * n / 2 := by
  have hchi_nat : (pathGraph n).chromaticNumber.toNat = 2 := by
    simp [chromaticNumber_pathGraph n hn]
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (pathGraph n)
  rw [← hc, ← coloringSum_recolorFin hchi_nat c]
  exact coloringSum_eq_of_bipartite_even hn heven (connected_pathGraph.mpr (by omega))
    (pathGraph_isBipartiteWith_even_odd n) (by simp [pathGraph_adj]) _

/-- For an even-order path of order `n ≥ 2`, the maximum chromatic sum is `3 * n / 2`. -/
theorem maxChromaticSum_pathGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    maxChromaticSum (pathGraph n) = 3 * n / 2 := by
  have hchi_nat : (pathGraph n).chromaticNumber.toNat = 2 := by
    simp [chromaticNumber_pathGraph n hn]
  obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (pathGraph n)
  rw [← hc, ← coloringSum_recolorFin hchi_nat c]
  exact coloringSum_eq_of_bipartite_even hn heven (connected_pathGraph.mpr (by omega))
    (pathGraph_isBipartiteWith_even_odd n) (by simp [pathGraph_adj]) _

private theorem coloringSum_pathGraph_of_odd_cases {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (c : (pathGraph n).Coloring (Fin 2)) :
    coloringSum c = 3 * (n / 2) + 1 ∨ coloringSum c = 3 * (n / 2) + 2 := by
  have hsum := coloringSum_bipartite_fin (by omega) (connected_pathGraph.mpr (by omega))
    (pathGraph_isBipartiteWith_even_odd n) (by simp [pathGraph_adj]) c
  have hne : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val :=
    fun h ↦ c.valid (by simp [pathGraph_adj]) (Fin.ext h)
  have := (c ⟨0, by omega⟩).isLt; have := (c ⟨1, by omega⟩).isLt
  obtain ⟨k, hk⟩ := hodd; rw [show n - n / 2 = n / 2 + 1 by omega] at hsum
  by_cases h0 : (c ⟨0, by omega⟩).val = 0
  · rw [hsum, h0, show (c ⟨1, by omega⟩).val = 1 by omega]; left; omega
  · rw [hsum, show (c ⟨0, by omega⟩).val = 1 by omega,
      show (c ⟨1, by omega⟩).val = 0 by omega]; right; omega

private def pathOddColoring {n : ℕ} (shift : ℕ) : (pathGraph n).Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ ⟨(v.val + shift) % 2, Nat.mod_lt _ (by omega)⟩) fun hadj hEq ↦ by
    rw [pathGraph_adj] at hadj; have := congrArg Fin.val hEq; dsimp at this; omega

private theorem coloringSum_pathOddColoring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (s : ℕ) :
    coloringSum (pathOddColoring (n := n) s) = 3 * (n / 2) + 1 + s % 2 := by
  have hsum := coloringSum_bipartite_fin (by omega) (connected_pathGraph.mpr (by omega))
    (pathGraph_isBipartiteWith_even_odd n) (by simp [pathGraph_adj]) (pathOddColoring (n := n) s)
  have h0 : (pathOddColoring (n := n) s ⟨0, by omega⟩).val = s % 2 := by
    change (0 + s) % 2 = s % 2; rw [zero_add]
  have h1 : (pathOddColoring (n := n) s ⟨1, by omega⟩).val = (1 + s) % 2 := rfl
  have h1s : (1 + s) % 2 = 1 - s % 2 := by
    rw [Nat.add_mod]; have := Nat.mod_two_eq_zero_or_one s; omega
  obtain ⟨k, hk⟩ := hodd; rw [h0, h1, h1s, show n - n / 2 = n / 2 + 1 by omega] at hsum
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp [hs] at hsum ⊢ <;> omega

/-- For an odd-order path of order `n ≥ 3`, the minimum chromatic sum is `3 * (n / 2) + 1`. -/
theorem minChromaticSum_pathGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    minChromaticSum (pathGraph n) = 3 * (n / 2) + 1 := by
  have hchi_nat : (pathGraph n).chromaticNumber.toNat = 2 := by
    simp [chromaticNumber_pathGraph n (by omega)]
  refine le_antisymm ?_ ?_
  · rw [← show coloringSum (pathOddColoring (n := n) 0) = 3 * (n / 2) + 1 by
        simpa using coloringSum_pathOddColoring hn hodd 0,
      ← coloringSum_recolorFin hchi_nat.symm (pathOddColoring (n := n) 0)]
    exact minChromaticSum_le_of_coloring _
  · obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (pathGraph n)
    rw [← hc, ← coloringSum_recolorFin hchi_nat c]
    rcases coloringSum_pathGraph_of_odd_cases hn hodd (recolorFin hchi_nat c) with h | h <;> omega

/-- For an odd-order path of order `n ≥ 3`, the maximum chromatic sum is `3 * (n / 2) + 2`. -/
theorem maxChromaticSum_pathGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    maxChromaticSum (pathGraph n) = 3 * (n / 2) + 2 := by
  have hchi_nat : (pathGraph n).chromaticNumber.toNat = 2 := by
    simp [chromaticNumber_pathGraph n (by omega)]
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (pathGraph n)
    rw [← hc, ← coloringSum_recolorFin hchi_nat c]
    rcases coloringSum_pathGraph_of_odd_cases hn hodd (recolorFin hchi_nat c) with h | h <;> omega
  · rw [← show coloringSum (pathOddColoring (n := n) 1) = 3 * (n / 2) + 2 by
        simpa using coloringSum_pathOddColoring hn hodd 1,
      ← coloringSum_recolorFin hchi_nat.symm (pathOddColoring (n := n) 1)]
    exact le_maxChromaticSum_of_coloring _

private theorem coloringSum_cycleGraph_tricoloring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    coloringSum (cycleGraph.tricoloring n) = 3 * ((n + 1) / 2) := by
  classical
  let c := cycleGraph.tricoloring n; let vn : Fin n := ⟨n - 1, by omega⟩
  have hvn_even : (n - 1) % 2 = 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have hterm : ∀ v : Fin n, ((c v).val + 1) =
      (if Even v.val then 1 else 2) + (if v = vn then 2 else 0) := fun v ↦ by
    change (if v.val = n - 1 then (2 : Fin 3) else ⟨v.val % 2, by omega⟩).val + 1 = _
    by_cases hv : v = vn
    · subst hv; have hev : Even vn.val := Nat.even_iff.mpr hvn_even; simp [vn, hev]
    · have hv' : v.val ≠ n - 1 := fun h ↦ hv (Fin.ext h)
      simp only [hv, hv', ↓reduceIte, add_zero]
      by_cases hev : Even v.val
      · have := Nat.even_iff.mp hev; simp [hev]; omega
      · have hne0 : v.val % 2 ≠ 0 := Nat.even_iff.mpr.mt hev; simp [hev]; omega
  rw [coloringSum_def]
  calc ∑ v : Fin n, ((c v).val + 1)
        = (∑ v : Fin n, (if Even v.val then 1 else 2)) + ∑ v : Fin n, (if v = vn then 2 else 0) :=
      by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ hterm v
    _ = (n - n / 2) * 1 + (n / 2) * 2 + 2 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        card_filter_even_fin n, card_filter_not_even_fin n, Finset.sum_ite_eq']; simp
    _ = 3 * ((n + 1) / 2) := by obtain ⟨k, hk⟩ := hodd; omega

private theorem coloringSum_cycleGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (c : (cycleGraph n).Coloring (Fin 2)) : coloringSum c = 3 * n / 2 := by
  have hm : n - 1 + 1 = n := by omega
  have hconn : (cycleGraph n).Connected := hm ▸ (connected_cycleGraph_add_one (n := n - 1))
  have hadj01 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (cycleGraph_adj_iff_mod hn).mpr (.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]))
  exact coloringSum_eq_of_bipartite_even hn heven hconn
    (cycleGraph_isBipartiteWith_even_odd hn heven) hadj01 c

/-- For any cycle of order `n ≥ 2`, the minimum chromatic sum is `3 * ((n + 1) / 2)`. -/
theorem minChromaticSum_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    minChromaticSum (cycleGraph n) = 3 * ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hchi_nat : (cycleGraph n).chromaticNumber.toNat = 2 := by
      simp [chromaticNumber_cycleGraph_of_even n hn heven]
    obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (cycleGraph n)
    rw [← hc, ← coloringSum_recolorFin hchi_nat c, coloringSum_cycleGraph_of_even hn heven _]
    obtain ⟨k, hk⟩ := heven; omega
  · have hn3 : 3 ≤ n := by
      by_contra hlt; have hn2 : n = 2 := by omega
      subst hn2; exact (Nat.not_odd_iff.mpr rfl) hodd
    have hchi_nat : (cycleGraph n).chromaticNumber.toNat = 3 := by
      simp [chromaticNumber_cycleGraph_of_odd n hn hodd]
    refine le_antisymm ?_ ?_
    · rw [← coloringSum_cycleGraph_tricoloring hn3 hodd,
        ← coloringSum_recolorFin hchi_nat.symm (cycleGraph.tricoloring n)]
      exact minChromaticSum_le_of_coloring _
    · obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (cycleGraph n)
      rw [← hc, ← coloringSum_recolorFin hchi_nat c]
      let c' := recolorFin hchi_nat c; change 3 * ((n + 1) / 2) ≤ coloringSum c'
      rw [coloringSum_three_eq c']
      have htot := sum_colorClassCard_three c'; rw [Fintype.card_fin] at htot
      have hc0 := two_mul_colorClassCard_le_cycle hn c' 0
      have hc1 := two_mul_colorClassCard_le_cycle hn c' 1
      obtain ⟨k, hk⟩ := hodd; omega

/-- For an even-order cycle of order `n ≥ 2`, the maximum chromatic sum is `3 * n / 2`. -/
theorem maxChromaticSum_cycleGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    maxChromaticSum (cycleGraph n) = 3 * n / 2 := by
  have hchi_nat : (cycleGraph n).chromaticNumber.toNat = 2 := by
    simp [chromaticNumber_cycleGraph_of_even n hn heven]
  obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (cycleGraph n)
  rw [← hc, ← coloringSum_recolorFin hchi_nat c]; exact coloringSum_cycleGraph_of_even hn heven _

/-- Counterexample on `cycleGraph 4` refuting `5 * n / 2` for even cycles. -/
theorem thm3_4_even_counterexample_cycle4 :
    maxChromaticSum (cycleGraph 4) = 6 ∧ maxChromaticSum (cycleGraph 4) ≠ 5 * 4 / 2 := by
  have h := maxChromaticSum_cycleGraph_of_even (n := 4) (by omega) ⟨2, rfl⟩; omega

/-- For an odd-order cycle of order `n ≥ 3`, the maximum chromatic sum is `5 * (n / 2) + 1`. -/
theorem maxChromaticSum_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    maxChromaticSum (cycleGraph n) = 5 * (n / 2) + 1 := by
  have hchi : (cycleGraph n).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd n (by omega) hodd
  have hchi_nat : (cycleGraph n).chromaticNumber.toNat = 3 := by simp [hchi]
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (cycleGraph n)
    rw [← hc, ← coloringSum_recolorFin hchi_nat c]
    let c' := recolorFin hchi_nat c; change coloringSum c' ≤ 5 * (n / 2) + 1
    rw [coloringSum_three_eq c']
    have htot := sum_colorClassCard_three c'; rw [Fintype.card_fin] at htot
    have hc0 : 1 ≤ colorClassCard c' 0 := one_le_colorClassCard (by simp [hchi]) c' 0
    have hc2 := two_mul_colorClassCard_le_cycle (by omega) c' 2
    obtain ⟨k, hk⟩ := hodd; omega
  · let cMax : (cycleGraph n).Coloring (Fin 3) :=
      (cycleGraph n).recolorOfEquiv (Equiv.swap (0 : Fin 3) 2)
        (cycleGraph.tricoloring n)
    have hsumMax : coloringSum cMax = 5 * (n / 2) + 1 := by
      have h1 := coloringSum_cycleGraph_tricoloring hn hodd
      have hsum_add : coloringSum (cycleGraph.tricoloring n) + coloringSum cMax =
          4 * n := by
        simp only [coloringSum_def, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun v _ ↦ show
            ((cycleGraph.tricoloring n v).val + 1) + ((cMax v).val + 1) = 4 from by
          have hc : cMax v =
              Equiv.swap (0 : Fin 3) 2 (cycleGraph.tricoloring n v) := rfl
          rw [hc]; match cycleGraph.tricoloring n v with
          | 0 => simp | 1 => decide | 2 => simp]
        simp [mul_comm]
      obtain ⟨k, hk⟩ := hodd; omega
    rw [← hsumMax, ← coloringSum_recolorFin hchi_nat.symm cMax]
    exact le_maxChromaticSum_of_coloring _

/-! ### Section 3.1: Degree-Extension Helpers and Theorems 3.3 and 3.4 -/

private theorem hasExt_of {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : IsCompleteDegreeExtension G H) : HasCompleteDegreeExtension G := by
  rw [hasCompleteDegreeExtension_def]; exact ⟨H, h⟩

private def matchingOfInvolution {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, Gᶜ.Adj v (f v)) : (Gᶜ).Subgraph where
  verts := Set.univ
  Adj u v := v = f u
  adj_sub := by rintro u v rfl; exact hadj u
  edge_vert := by intros; trivial
  symm := ⟨by rintro u v rfl; exact (hinv u).symm⟩

private theorem matchingOfInvolution_isPerfectMatching {V : Type*} (G : SimpleGraph V)
    (f : V → V) (hinv : ∀ v, f (f v) = v) (hadj : ∀ v, Gᶜ.Adj v (f v)) :
    (matchingOfInvolution G f hinv hadj).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; exact fun v ↦ ⟨f v, rfl, fun _ hw ↦ hw⟩

private theorem degree_le_add_one_of_ext {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] [∀ v, Fintype (H.neighborSet v)]
    (hH : IsCompleteDegreeExtension G H) (v : V) : H.degree v ≤ G.degree v + 1 := by
  classical
  rcases isCompleteDegreeExtension_iff.mp hH with ⟨_, _, M, hM, hEq⟩
  obtain ⟨w, _, hwuniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) v
  have hsub : H.neighborFinset v ⊆ insert w (G.neighborFinset v) := fun u hu ↦ by
    rw [mem_neighborFinset, hEq, sup_adj] at hu; rcases hu with hG | hM'
    · exact Finset.mem_insert_of_mem ((mem_neighborFinset G v u).mpr hG)
    · rw [Finset.mem_insert, hwuniq u hM']; exact .inl rfl
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private theorem pathGraph_degree_le_two {n : ℕ}
    [∀ v : Fin n, Fintype ((pathGraph n).neighborSet v)] (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  classical
  let a : Fin n := ⟨v.val - 1, by omega⟩
  let b : Fin n := ⟨min (v.val + 1) (n - 1), by omega⟩
  have hsub : (pathGraph n).neighborFinset v ⊆ {a, b} := fun u hu ↦ by
    rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu with h | h
    · exact .inr (Fin.ext (by dsimp [b]; omega))
    · exact .inl (Fin.ext (by dsimp [a]; omega))
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem cycleGraph_degree_le_two {n : ℕ} (hn : 2 ≤ n)
    [∀ v : Fin n, Fintype ((cycleGraph n).neighborSet v)] (v : Fin n) :
    (cycleGraph n).degree v ≤ 2 := by
  classical
  let a : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let b : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hsub : (cycleGraph n).neighborFinset v ⊆ {a, b} := fun u hu ↦ by
    rw [mem_neighborFinset, cycleGraph_adj_iff_mod hn] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu with h | h
    · right; apply Fin.ext; dsimp [b]
      by_cases hu1 : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hu1] at h
        rw [h, show u.val + 1 + n - 1 = u.val + n by omega,
          mod_eq_sub_of_lt_two_mul (a := u.val + n) (n := n) (by omega) (by omega)]; omega
      · rw [show u.val + 1 = n by omega, Nat.mod_self] at h
        rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · exact .inl (Fin.ext h)
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem ext_three_colorable_and_chi_cases {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hH : IsCompleteDegreeExtension G H) (hconnG : G.Connected)
    (hdegG : ∀ v, G.degree v ≤ 2) (hcard : 5 ≤ Fintype.card V) :
    H.chromaticNumber.toNat = 2 ∨ H.chromaticNumber.toNat = 3 ∧ H.chromaticNumber = 3 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : H.Connected := Connected.mk fun a b ↦ (hconnG.preconnected a b).mono hH.le
  have hdeg : ∀ v : V, H.degree v ≤ 3 := fun v ↦
    (degree_le_add_one_of_ext hH v).trans (Nat.succ_le_succ (hdegG v))
  have hclique : H.CliqueFree 4 := fun S hS ↦ by
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ S := by
      by_contra hall; push Not at hall
      have := hS.2; rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at this; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hS.2]; omega)
    have hclosed : ∀ a ∈ S, ∀ b : V, H.Adj a b → b ∈ S := fun a ha b hab ↦ by
      have heq := Finset.eq_of_subset_of_card_le (fun x hx ↦ (mem_neighborFinset H a x).mpr
        (hS.1 ha (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm)) (by
        rw [Finset.card_erase_of_mem ha, hS.2, card_neighborFinset_eq_degree]; exact hdeg a)
      exact Finset.mem_of_mem_erase (heq ▸ (mem_neighborFinset H a b).mpr hab)
    obtain ⟨p⟩ := hconn v₀ w
    have hwalk : ∀ {x y : V}, H.Walk x y → x ∈ S → y ∈ S := fun q ↦ by
      induction q with | nil => exact id | cons hab _ ih => exact fun ha ↦ ih (hclosed _ ha _ hab)
    exact hw (hwalk p hv₀)
  have hchi_le : H.chromaticNumber ≤ 3 :=
    (SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree le_rfl hdeg hclique).chromaticNumber_le
  have hne : H.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hchi_le
  have hle : H.chromaticNumber.toNat ≤ 3 := ENat.toNat_le_of_le_natCast hchi_le
  have hge : 2 ≤ H.chromaticNumber.toNat := by
    have h := hH.two_le_chromaticNumber
    rw [← ENat.natCast_toNat_eq_self.mpr hne] at h; exact Nat.cast_le.mp h
  by_cases h2 : H.chromaticNumber.toNat = 2
  · exact .inl h2
  · have h3 : H.chromaticNumber.toNat = 3 := by omega
    exact .inr ⟨h3, by rw [← ENat.natCast_toNat_eq_self.mpr hne, h3]; rfl⟩

private def fin4Swap0213 (v : Fin 4) : Fin 4 :=
  match v with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1

private theorem fin4Swap0213_invol (v : Fin 4) : fin4Swap0213 (fin4Swap0213 v) = v := by
  fin_cases v <;> rfl

private theorem fin4Swap0213_compl_path4 (v : Fin 4) : (pathGraph 4)ᶜ.Adj v (fin4Swap0213 v) := by
  fin_cases v <;> simp [SimpleGraph.compl_adj, pathGraph_adj, fin4Swap0213]

private theorem fin4_matching_adj_of_path4_le {G : SimpleGraph (Fin 4)} (hle : pathGraph 4 ≤ G)
    {M : (Gᶜ).Subgraph} (hM : M.IsPerfectMatching) (u v : Fin 4) :
    M.Adj u v ↔ v = fin4Swap0213 u := by
  have hm := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  have hsub : ∀ {a b : Fin 4}, M.Adj a b → (pathGraph 4)ᶜ.Adj a b := fun hab ↦
    ⟨(M.adj_sub hab).1, fun hP ↦ (M.adj_sub hab).2 (hle hP)⟩
  have h02 : M.Adj 0 2 := by
    obtain ⟨w, hw, _⟩ := hm 2; have h := hsub hw
    rw [SimpleGraph.compl_adj, pathGraph_adj] at h; fin_cases w <;> simp at h; exact hw.symm
  have h13 : M.Adj 1 3 := by
    obtain ⟨w, hw, _⟩ := hm 1; have h := hsub hw
    rw [SimpleGraph.compl_adj, pathGraph_adj] at h; fin_cases w <;> simp at h; exact hw
  refine ⟨fun huv ↦ ?_, fun h ↦ by
    subst h; fin_cases u <;> [exact h02; exact h13; exact h02.symm; exact h13.symm]⟩
  fin_cases u <;>
    [exact (hm 0).unique huv h02; exact (hm 1).unique huv h13;
     exact (hm 2).unique huv h02.symm; exact (hm 3).unique huv h13.symm]

private def path4Ext : SimpleGraph (Fin 4) :=
  pathGraph 4 ⊔ (matchingOfInvolution (pathGraph 4) fin4Swap0213 fin4Swap0213_invol
    fin4Swap0213_compl_path4).spanningCoe

private theorem path4Ext_adj_iff (u v : Fin 4) :
    path4Ext.Adj u v ↔ (pathGraph 4).Adj u v ∨ v = fin4Swap0213 u := Iff.rfl

private def path4ColorMin : path4Ext.Coloring (Fin 3) :=
  Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0) fun {u v} huv ↦ by
    rw [path4Ext_adj_iff] at huv
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, fin4Swap0213] at huv <;> decide

private theorem path4Ext_spec :
    IsCompleteDegreeExtension (pathGraph 4) path4Ext ∧ path4Ext.chromaticNumber = 3 ∧
      ∀ {H : SimpleGraph (Fin 4)}, IsCompleteDegreeExtension (pathGraph 4) H → H = path4Ext := by
  have hH₀ : IsCompleteDegreeExtension (pathGraph 4) path4Ext :=
    isCompleteDegreeExtension_iff.mpr ⟨by simp, ⟨2, by simp⟩,
      matchingOfInvolution (pathGraph 4) fin4Swap0213 fin4Swap0213_invol fin4Swap0213_compl_path4,
      matchingOfInvolution_isPerfectMatching _ _ _ _, rfl⟩
  have hge3 : 3 ≤ path4Ext.chromaticNumber := by
    refine le_chromaticNumber_of_pairwise_adj (by simp)
      (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 4)) ?_
    intro i j hij; rw [path4Ext_adj_iff]
    fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, fin4Swap0213]
  refine ⟨hH₀, le_antisymm path4ColorMin.colorable.chromaticNumber_le hge3, fun {H} hH ↦ ?_⟩
  rcases isCompleteDegreeExtension_iff.mp hH with ⟨_, _, M, hM, hEq⟩
  rw [hEq]; ext u v; rw [path4Ext_adj_iff]
  simp only [SimpleGraph.sup_adj, SimpleGraph.Subgraph.spanningCoe_adj,
    fin4_matching_adj_of_path4_le le_rfl hM]

private theorem path4Ext_coloringSum_range (c : path4Ext.Coloring (Fin 3)) :
    7 ≤ coloringSum c ∧ coloringSum c ≤ 9 := by
  have h01 : (c 0).val ≠ (c 1).val :=
    Fin.val_ne_of_ne (c.valid ((path4Ext_adj_iff 0 1).mpr (.inl (by simp [pathGraph_adj]))))
  have h12 : (c 1).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid ((path4Ext_adj_iff 1 2).mpr (.inl (by simp [pathGraph_adj]))))
  have h02 : (c 0).val ≠ (c 2).val :=
    Fin.val_ne_of_ne (c.valid ((path4Ext_adj_iff 0 2).mpr (.inr rfl)))
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  rw [coloringSum_def, Fin.sum_univ_four]; omega

/-- For the path graph of order `4`, the extended minimum chromatic sum is `7`. -/
theorem extMinChromaticSum_pathGraph_four : extMinChromaticSum (pathGraph 4) = 7 := by
  obtain ⟨hH₀, hchi, huniq⟩ := path4Ext_spec
  have hchi_nat : path4Ext.chromaticNumber.toNat = 3 := by simp [hchi]
  refine le_antisymm ?_ ?_
  · have hcMin : coloringSum path4ColorMin = 7 := by
      rw [coloringSum_def, Fin.sum_univ_four]; rfl
    refine (extMinChromaticSum_le hH₀).trans ?_
    rw [← hcMin, ← coloringSum_recolorFin hchi_nat.symm path4ColorMin]
    exact minChromaticSum_le_of_coloring _
  · obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum (hasExt_of hH₀)
    rw [huniq hH] at hmin; obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum path4Ext
    rw [← hmin, ← hc, ← coloringSum_recolorFin hchi_nat c]
    exact (path4Ext_coloringSum_range (recolorFin hchi_nat c)).1

/-- For the path graph of order `4`, the extended maximum chromatic sum is `9`. -/
theorem extMaxChromaticSum_pathGraph_four : extMaxChromaticSum (pathGraph 4) = 9 := by
  obtain ⟨hH₀, hchi, huniq⟩ := path4Ext_spec
  have hchi_nat : path4Ext.chromaticNumber.toNat = 3 := by simp [hchi]
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH, hmax⟩ := exists_ext_eq_extMaxChromaticSum (hasExt_of hH₀)
    rw [huniq hH] at hmax; obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum path4Ext
    rw [← hmax, ← hc, ← coloringSum_recolorFin hchi_nat c]
    exact (path4Ext_coloringSum_range (recolorFin hchi_nat c)).2
  · let cMax : path4Ext.Coloring (Fin 3) :=
      Coloring.mk (fun v ↦ match v with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 2) (by
        intro u v huv; rw [path4Ext_adj_iff] at huv
        fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, fin4Swap0213] at huv <;> decide)
    have hcMax : coloringSum cMax = 9 := by rw [coloringSum_def, Fin.sum_univ_four]; rfl
    refine le_trans ?_ (le_extMaxChromaticSum hH₀)
    rw [← hcMax, ← coloringSum_recolorFin hchi_nat.symm cMax]
    exact le_maxChromaticSum_of_coloring _

private def shift3InvVal (n x : ℕ) : ℕ :=
  if x % 2 = 0 then (if x + 3 < n then x + 3 else x + 3 - n)
  else if 3 ≤ x then x - 3 else x + n - 3

private theorem shift3InvVal_lt {n x : ℕ} (hn : 6 ≤ n) (hx : x < n) : shift3InvVal n x < n := by
  dsimp [shift3InvVal]; split_ifs <;> omega

private theorem shift3InvVal_spec {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) (hx : x < n) :
    shift3InvVal n (shift3InvVal n x) = x ∧ shift3InvVal n x % 2 = 1 - x % 2 ∧
    (x ≠ shift3InvVal n x ∧
      (shift3InvVal n x + 1) % n ≠ x ∧ (x + 1) % n ≠ shift3InvVal n x) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hE1 : ∀ {y}, y % 2 = 0 → y + 3 < n → shift3InvVal n y = y + 3 := fun a b ↦ by
    dsimp [shift3InvVal]; rw [ite_true_eq a, ite_true_eq b]
  have hE2 : ∀ {y}, y % 2 = 0 → ¬ y + 3 < n → shift3InvVal n y = y + 3 - n := fun a b ↦ by
    dsimp [shift3InvVal]; rw [ite_true_eq a, ite_false_eq b]
  have hO1 : ∀ {y}, y % 2 ≠ 0 → 3 ≤ y → shift3InvVal n y = y - 3 := fun a b ↦ by
    dsimp [shift3InvVal]; rw [ite_false_eq a, ite_true_eq b]
  have hO2 : ∀ {y}, y % 2 ≠ 0 → ¬ 3 ≤ y → shift3InvVal n y = y + n - 3 := fun a b ↦ by
    dsimp [shift3InvVal]; rw [ite_false_eq a, ite_false_eq b]
  by_cases hv : x % 2 = 0
  · by_cases hxt : x + 3 < n
    · rw [hE1 hv hxt, hO1 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega,
        succ_mod_ne hxt (by omega) (by omega), succ_mod_ne hx (by omega) (by omega)⟩
    · rw [hE2 hv hxt, hO2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega,
        succ_mod_ne (by omega) (by omega) (by omega), succ_mod_ne hx (by omega) (by omega)⟩
  · by_cases hge : 3 ≤ x
    · rw [hO1 hv hge, hE1 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega,
        succ_mod_ne (by omega) (by omega) (by omega), succ_mod_ne hx (by omega) (by omega)⟩
    · rw [hO2 hv hge, hE2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega,
        succ_mod_ne (by omega) (by omega) (by omega), succ_mod_ne hx (by omega) (by omega)⟩

private def shift3Inv (n : ℕ) (hn : 6 ≤ n) (v : Fin n) : Fin n :=
  ⟨shift3InvVal n v.val, shift3InvVal_lt hn v.isLt⟩

private theorem extMin_bipartite_eq {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    {G : SimpleGraph (Fin n)} (hle : G ≤ cycleGraph n)
    (hbipG : G.IsBipartiteWith {v : Fin n | Even v.val} {v : Fin n | Odd v.val}) :
    extMinChromaticSum G = 3 * n / 2 := by
  have hadjM : ∀ v : Fin n, Gᶜ.Adj v (shift3Inv n hn v) := fun v ↦ by
    have hs := (shift3InvVal_spec hn heven v.isLt).2.2
    rw [SimpleGraph.compl_adj]
    refine ⟨fun h ↦ hs.1 (congrArg Fin.val h), fun hG ↦ ?_⟩
    have hc := (cycleGraph_adj_iff_mod (by omega)).mp (hle hG)
    exact hc.elim (fun h' ↦ hs.2.1 h'.symm) (fun h' ↦ hs.2.2 h'.symm)
  let M := matchingOfInvolution G (shift3Inv n hn)
    (fun v ↦ Fin.ext (shift3InvVal_spec hn heven v.isLt).1) hadjM
  let H := G ⊔ M.spanningCoe
  have hH : IsCompleteDegreeExtension G H :=
    isCompleteDegreeExtension_iff.mpr ⟨by simp; omega, by simp [heven], M,
      matchingOfInvolution_isPerfectMatching _ _ _ _, rfl⟩
  refine le_antisymm ?_
    (by simpa using three_mul_card_div_two_le_extMinChromaticSum (hasExt_of hH))
  have hadjPar : ∀ {u v : Fin n}, H.Adj u v → (Even u.val ↔ ¬ Even v.val) := fun {u v} huv ↦ by
    rcases huv with hG | hM
    · rcases hbipG.mem_of_adj hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨fun _ ↦ Nat.not_even_iff_odd.mpr hv, fun _ ↦ hu⟩
      · exact ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hu), fun h ↦ absurd hv h⟩
    · change v = shift3Inv n hn u at hM; subst hM
      change Even u.val ↔ ¬ Even (shift3InvVal n u.val)
      rw [Nat.even_iff, Nat.even_iff, (shift3InvVal_spec hn heven u.isLt).2.1]; omega
  have hbipH := isBipartiteWith_even_odd_of hadjPar
  have hchi_nat : H.chromaticNumber.toNat = 2 := by
    simp [le_antisymm hbipH.isBipartite.chromaticNumber_le hH.two_le_chromaticNumber]
  let c : H.Coloring (Fin 2) :=
    Coloring.mk (fun v ↦ if Even v.val then 0 else 1) fun {u v} huv ↦ by
      by_cases hu : Even u.val
      · simp [hu, (hadjPar huv).mp hu]
      · simp [hu, not_not.mp ((hadjPar huv).not.mp hu)]
  have hsum : coloringSum c = 3 * n / 2 := by
    classical
    rw [coloringSum_def]
    simp_rw [show ∀ v : Fin n, (c v).val + 1 = if Even v.val then 1 else 2 from fun v ↦ by
      change (if Even v.val then (0 : Fin 2) else 1).val + 1 = _; split_ifs <;> rfl]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      card_filter_even_fin n, card_filter_not_even_fin n]; obtain ⟨k, hk⟩ := heven; omega
  refine (extMinChromaticSum_le hH).trans ?_
  rw [← hsum, ← coloringSum_recolorFin hchi_nat.symm c]; exact minChromaticSum_le_of_coloring _

/-- For any even-order path of order `n ≥ 6`, the extended minimum chromatic sum is `3 * n / 2`. -/
theorem extMinChromaticSum_pathGraph_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    extMinChromaticSum (pathGraph n) = 3 * n / 2 :=
  extMin_bipartite_eq hn heven pathGraph_le_cycleGraph (pathGraph_isBipartiteWith_even_odd n)

private def pathMaxInvVal (n x : ℕ) : ℕ :=
  if x = 0 then n - 2 else if x = n - 2 then 0
  else if x = 1 then 3 else if x = 3 then 1
  else if x = 2 then 5 else if x = 5 then 2
  else if x % 2 = 0 then x + 3 else x - 3

private def pathMaxColorVal (x : ℕ) : ℕ :=
  if x = 0 then 2 else if x = 1 then 1 else if x = 2 then 0
  else if x = 3 then 2 else if x % 2 = 0 then 1 else 2

private theorem pathMaxColorVal_lt (x : ℕ) : pathMaxColorVal x < 3 := by
  dsimp [pathMaxColorVal]; split_ifs <;> omega

private theorem pathMaxColorVal_succ {x : ℕ} : pathMaxColorVal x ≠ pathMaxColorVal (x + 1) := by
  by_cases h0 : x = 0; · subst h0; decide
  by_cases h1 : x = 1; · subst h1; decide
  by_cases h2 : x = 2; · subst h2; decide
  by_cases h3 : x = 3; · subst h3; decide
  dsimp [pathMaxColorVal]
  have hx1 : ¬ x + 1 = 1 := by omega
  have hx2 : ¬ x + 1 = 2 := by omega
  have hx3 : ¬ x + 1 = 3 := by omega
  simp only [h0, h1, h2, h3, hx1, hx2, hx3, ↓reduceIte]; split_ifs <;> omega

private theorem pathMaxInvVal_eq_of_ge6 {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (x = 0 → pathMaxInvVal n x = n - 2) ∧ (x = n - 2 → pathMaxInvVal n x = 0) ∧
    (x = 1 → pathMaxInvVal n x = 3) ∧ (x = 3 → pathMaxInvVal n x = 1) ∧
    (x = 2 → pathMaxInvVal n x = 5) ∧ (x = 5 → pathMaxInvVal n x = 2) ∧
    (x ≠ 0 → x ≠ n - 2 → x ≠ 1 → x ≠ 3 → x ≠ 2 → x ≠ 5 →
      pathMaxInvVal n x = if x % 2 = 0 then x + 3 else x - 3) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  dsimp [pathMaxInvVal]
  refine ⟨fun h ↦ ite_true_eq h, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega),
      ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega),
      ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h]
  · intro h0 hnm2 h1 h3 h2 h5
    rw [ite_false_eq h0, ite_false_eq hnm2, ite_false_eq h1, ite_false_eq h3,
      ite_false_eq h2, ite_false_eq h5]

private theorem pathMaxInvVal_spec {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) (hx : x < n) :
    pathMaxInvVal n x < n ∧ pathMaxInvVal n (pathMaxInvVal n x) = x ∧
    (x ≠ pathMaxInvVal n x ∧ ¬ (x + 1 = pathMaxInvVal n x ∨ pathMaxInvVal n x + 1 = x)) ∧
    pathMaxColorVal x ≠ pathMaxColorVal (pathMaxInvVal n x) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hL := pathMaxInvVal_eq_of_ge6 (x := x) hn heven
  have eval : ∀ {y : ℕ}, (y = 0 → pathMaxInvVal n y = n - 2) ∧ _ :=
    fun {y} ↦ pathMaxInvVal_eq_of_ge6 (x := y) hn heven
  by_cases h0 : x = 0
  · subst h0; rw [hL.1 rfl, eval.2.1 rfl]
    refine ⟨by omega, rfl, by omega, ?_⟩; dsimp [pathMaxColorVal]; split_ifs <;> omega
  by_cases hnm2 : x = n - 2
  · rw [hL.2.1 hnm2, eval.1 rfl]
    refine ⟨by omega, hnm2.symm, by omega, ?_⟩
    subst hnm2; dsimp [pathMaxColorVal]; split_ifs <;> omega
  by_cases h1 : x = 1
  · subst h1; rw [hL.2.2.1 rfl, eval.2.2.2.1 rfl]
    refine ⟨by omega, rfl, by omega, ?_⟩; dsimp [pathMaxColorVal]; decide
  by_cases h3 : x = 3
  · subst h3; rw [hL.2.2.2.1 rfl, eval.2.2.1 rfl]
    refine ⟨by omega, rfl, by omega, ?_⟩; dsimp [pathMaxColorVal]; decide
  by_cases h2 : x = 2
  · subst h2; rw [hL.2.2.2.2.1 rfl, eval.2.2.2.2.2.1 rfl]
    refine ⟨by omega, rfl, by omega, ?_⟩; dsimp [pathMaxColorVal]; decide
  by_cases h5 : x = 5
  · subst h5; rw [hL.2.2.2.2.2.1 rfl, eval.2.2.2.2.1 rfl]
    refine ⟨by omega, rfl, by omega, ?_⟩; dsimp [pathMaxColorVal]; decide
  rw [hL.2.2.2.2.2.2 h0 hnm2 h1 h3 h2 h5]
  by_cases hev : x % 2 = 0
  · rw [ite_true_eq hev,
      eval.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      ite_false_eq (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩; dsimp [pathMaxColorVal]; split_ifs <;> omega
  · rw [ite_false_eq hev,
      eval.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      ite_true_eq (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩; dsimp [pathMaxColorVal]; split_ifs <;> omega

private def pathMaxInv (n : ℕ) (hn : 6 ≤ n) (heven : Even n) (v : Fin n) : Fin n :=
  ⟨pathMaxInvVal n v.val, (pathMaxInvVal_spec hn heven v.isLt).1⟩

/-- For any even-order path of order `n ≥ 6`, the extended maximum chromatic sum is
`5 * n / 2 - 1`. -/
theorem extMaxChromaticSum_pathGraph_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    extMaxChromaticSum (pathGraph n) = 5 * n / 2 - 1 := by
  have hadjM : ∀ v : Fin n, (pathGraph n)ᶜ.Adj v (pathMaxInv n hn heven v) := fun v ↦ by
    have hs := (pathMaxInvVal_spec hn heven v.isLt).2.2.1
    rw [SimpleGraph.compl_adj, pathGraph_adj]; exact ⟨fun heq ↦ hs.1 (congrArg Fin.val heq), hs.2⟩
  let M₀ := matchingOfInvolution (pathGraph n) (pathMaxInv n hn heven)
    (fun v ↦ Fin.ext (pathMaxInvVal_spec hn heven v.isLt).2.1) hadjM
  let H₀ := pathGraph n ⊔ M₀.spanningCoe
  have hH₀ : IsCompleteDegreeExtension (pathGraph n) H₀ :=
    isCompleteDegreeExtension_iff.mpr ⟨by simp; omega, by simp [heven], M₀,
      matchingOfInvolution_isPerfectMatching _ _ _ _, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH, hmax⟩ := exists_ext_eq_extMaxChromaticSum (hasExt_of hH₀)
    rw [← hmax]; obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum H; rw [← hc]
    rcases ext_three_colorable_and_chi_cases hH (connected_pathGraph.mpr (by omega))
      (fun v ↦ pathGraph_degree_le_two v) (by simp; omega) with h2 | ⟨h3, hchi3⟩
    · have hle : coloringSum c ≤ n * 2 := by simpa [Fintype.card_fin, h2] using coloringSum_le c
      omega
    · rw [← coloringSum_recolorFin h3 c]; let c' := recolorFin h3 c
      change coloringSum c' ≤ 5 * n / 2 - 1; rw [coloringSum_three_eq c']
      have htot := sum_colorClassCard_three c'; rw [Fintype.card_fin] at htot
      have hc0 : 1 ≤ colorClassCard c' 0 := one_le_colorClassCard (by simp [hchi3]) c' 0
      obtain ⟨M, hM⟩ := hH.exists_perfectMatching
      have hc2 : 2 * colorClassCard c' 2 ≤ n := by
        simpa [Fintype.card_fin, colorClassCard] using
          two_mul_card_le_of_isPerfectMatching hM (colorClass_isIndepSet c' 2)
      obtain ⟨k, hk⟩ := heven; omega
  · let c₀ : H₀.Coloring (Fin 3) :=
      Coloring.mk (fun v ↦ ⟨pathMaxColorVal v.val, pathMaxColorVal_lt v.val⟩) fun {u v} huv ↦ by
        rcases huv with hP | hM
        · rw [pathGraph_adj] at hP; rcases hP with h | h
          · rw [← h]; exact Fin.ne_of_val_ne pathMaxColorVal_succ
          · rw [← h]; exact Fin.ne_of_val_ne pathMaxColorVal_succ.symm
        · change v = pathMaxInv n hn heven u at hM; subst hM
          exact Fin.ne_of_val_ne (pathMaxInvVal_spec hn heven u.isLt).2.2.2
    have hchi_ge3 : 3 ≤ H₀.chromaticNumber := by
      have h12 : H₀.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := .inl (by simp [pathGraph_adj])
      have h23 : H₀.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := .inl (by simp [pathGraph_adj])
      have h13 : H₀.Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := .inr (Fin.ext (by
        change 3 = pathMaxInvVal n 1
        exact ((pathMaxInvVal_eq_of_ge6 (x := 1) hn heven).2.2.1 rfl).symm))
      refine le_chromaticNumber_of_pairwise_adj (by simp)
        (fun i : Fin 3 ↦ (⟨i.val + 1, by omega⟩ : Fin n)) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; exact h12; exact h13;
        exact h12.symm; exact absurd rfl hij; exact h23;
        exact h13.symm; exact h23.symm; exact absurd rfl hij]
    have hchi_nat : H₀.chromaticNumber.toNat = 3 := by
      simp [le_antisymm c₀.colorable.chromaticNumber_le hchi_ge3]
    have hsum : coloringSum c₀ = 5 * n / 2 - 1 := by
      classical
      have hbase : ∑ v : Fin n, (if Even v.val then 2 else 3) = 5 * n / 2 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          card_filter_even_fin n, card_filter_not_even_fin n]; obtain ⟨k, hk⟩ := heven; omega
      have hdiff : ∑ v : Fin n, (((c₀ v).val + 1) +
            ((if v = ⟨1, by omega⟩ then 1 else 0) + (if v = ⟨2, by omega⟩ then 1 else 0))) =
          ∑ v : Fin n, ((if Even v.val then 2 else 3) + if v = ⟨0, by omega⟩ then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        change pathMaxColorVal v.val + 1 + ((if v = ⟨1, _⟩ then 1 else 0) +
          (if v = ⟨2, _⟩ then 1 else 0)) =
          (if Even v.val then 2 else 3) + (if v = ⟨0, _⟩ then 1 else 0)
        simp only [Fin.ext_iff]; dsimp [pathMaxColorVal]
        by_cases hv : Even v.val
        · have hm : v.val % 2 = 0 := Nat.even_iff.mp hv
          simp only [hv, hm, ↓reduceIte]; split_ifs <;> omega
        · have hm : v.val % 2 ≠ 0 := fun h ↦ hv (Nat.even_iff.mpr h)
          simp only [hv, hm, ↓reduceIte]; split_ifs <;> omega
      rw [Finset.sum_add_distrib (f := fun v : Fin n ↦ (c₀ v).val + 1),
        Finset.sum_add_distrib (f := fun v : Fin n ↦ if v = ⟨1, by omega⟩ then 1 else 0),
        Finset.sum_add_distrib (f := fun v : Fin n ↦ if Even v.val then 2 else 3),
        ← coloringSum_def, hbase, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
        at hdiff
      simp only [Finset.mem_univ, ↓reduceIte] at hdiff; omega
    refine le_trans ?_ (le_extMaxChromaticSum hH₀)
    rw [← hsum, ← coloringSum_recolorFin hchi_nat.symm c₀]; exact le_maxChromaticSum_of_coloring _

private theorem cycle4_ext_eq_top {H : SimpleGraph (Fin 4)}
    (hH : IsCompleteDegreeExtension (cycleGraph 4) H) : H = ⊤ := by
  rcases isCompleteDegreeExtension_iff.mp hH with ⟨_, _, M, hM, hEq⟩
  have hle : pathGraph 4 ≤ cycleGraph 4 := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at huv <;> decide
  rw [hEq]; ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj, SimpleGraph.Subgraph.spanningCoe_adj,
    fin4_matching_adj_of_path4_le hle hM]
  fin_cases u <;> fin_cases v <;> simp [cycleGraph_adj_iff_mod (by omega : 2 ≤ 4), fin4Swap0213]

private theorem cycle4_has_ext_top :
    IsCompleteDegreeExtension (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := by
  have hadjM : ∀ v : Fin 4, (cycleGraph 4)ᶜ.Adj v (fin4Swap0213 v) := fun v ↦ by
    fin_cases v <;> simp [SimpleGraph.compl_adj, cycleGraph_adj_iff_mod, fin4Swap0213]
  let M₀ := matchingOfInvolution (cycleGraph 4) fin4Swap0213 fin4Swap0213_invol hadjM
  have hH₀ : IsCompleteDegreeExtension (cycleGraph 4) (cycleGraph 4 ⊔ M₀.spanningCoe) :=
    isCompleteDegreeExtension_iff.mpr ⟨by simp, ⟨2, by simp⟩, M₀,
      matchingOfInvolution_isPerfectMatching _ _ _ _, rfl⟩
  rwa [cycle4_ext_eq_top hH₀] at hH₀

private theorem top_fin4_coloringSum_eq
    (c : (⊤ : SimpleGraph (Fin 4)).Coloring
      (Fin (⊤ : SimpleGraph (Fin 4)).chromaticNumber.toNat)) :
    coloringSum c = 10 := by
  have hchi : (⊤ : SimpleGraph (Fin 4)).chromaticNumber.toNat = 4 := by simp
  let c' := recolorFin hchi c
  have hbij : Function.Bijective c' :=
    (Fintype.bijective_iff_injective_and_card c').mpr ⟨Hom.injective_of_top_hom c', rfl⟩
  rw [← coloringSum_recolorFin hchi c, coloringSum_def]
  calc ∑ v : Fin 4, ((c' v).val + 1) = ∑ i : Fin 4, (i.val + 1) :=
        Fintype.sum_bijective c' hbij _ _ fun _ ↦ rfl
    _ = 10 := by decide

/-- For the `4`-cycle, the extended minimum chromatic sum is `10`. -/
theorem extMinChromaticSum_cycleGraph_four : extMinChromaticSum (cycleGraph 4) = 10 := by
  obtain ⟨H, hH, hmin⟩ := exists_ext_eq_extMinChromaticSum (hasExt_of cycle4_has_ext_top)
  rw [cycle4_ext_eq_top hH] at hmin
  obtain ⟨c, hc⟩ := exists_coloring_eq_minChromaticSum (⊤ : SimpleGraph (Fin 4))
  rw [← hmin, ← hc, top_fin4_coloringSum_eq c]

/-- For the `4`-cycle, the extended maximum chromatic sum is `10`. -/
theorem extMaxChromaticSum_cycleGraph_four : extMaxChromaticSum (cycleGraph 4) = 10 := by
  obtain ⟨H, hH, hmax⟩ := exists_ext_eq_extMaxChromaticSum (hasExt_of cycle4_has_ext_top)
  rw [cycle4_ext_eq_top hH] at hmax
  obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum (⊤ : SimpleGraph (Fin 4))
  rw [← hmax, ← hc, top_fin4_coloringSum_eq c]

/-- For any even-order cycle of order `n ≥ 6`, the extended minimum chromatic sum is `3 * n / 2`. -/
theorem extMinChromaticSum_cycleGraph_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    extMinChromaticSum (cycleGraph n) = 3 * n / 2 :=
  extMin_bipartite_eq hn heven le_rfl (cycleGraph_isBipartiteWith_even_odd (by omega) heven)

private theorem two_mul_card_lt_of_isIndepSet_of_not_colorable_two {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin n)} (hH : IsCompleteDegreeExtension (cycleGraph n) H)
    (hncol : ¬ H.Colorable 2) {S : Finset (Fin n)} (hS : H.IsIndepSet (S : Set (Fin n))) :
    2 * S.card < n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one' n]; exact Nat.mod_eq_of_lt (by omega)
  have hle : cycleGraph n ≤ H := hH.le
  have h2le : 2 * S.card ≤ n := two_mul_card_le_of_isIndepSet_cycleGraph hn
    (fun a ha b hb hab hadj ↦ hS ha hb hab (hle hadj))
  by_contra hlt; have h2eq : 2 * S.card = n := by omega
  have hg_iff := (two_mul_card_le_and_mem_iff_of_adj_inj hS (add_left_injective 1) fun v ↦
    hle ((cycleGraph_adj_iff_mod hn).mpr (.inr (by rw [Fin.val_add, h1val])))).2
    (by simpa [Fintype.card_fin] using h2eq)
  rcases isCompleteDegreeExtension_iff.mp hH with ⟨_, _, M, hM, hEq⟩
  have hm := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : Fin n → Fin n := fun v ↦ Classical.choose (hm v).exists
  have hf_adj : ∀ v : Fin n, M.Adj v (f v) := fun v ↦ Classical.choose_spec (hm v).exists
  have hf_inv : ∀ v : Fin n, f (f v) = v := fun v ↦
    (hm (f v)).unique (hf_adj (f v)) (M.adj_symm (hf_adj v))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := congrArg f hab; simpa [hf_inv] using this
  have hf_iff := (two_mul_card_le_and_mem_iff_of_adj_inj hS hf_inj
    (fun v ↦ by rw [hEq, SimpleGraph.sup_adj]; exact .inr (hf_adj v))).2
    (by simpa [Fintype.card_fin] using h2eq)
  have hflip : ∀ {u v : Fin n}, H.Adj u v → (u ∈ S ↔ v ∉ S) := fun {u v} huv ↦ by
    rw [hEq, SimpleGraph.sup_adj, SimpleGraph.Subgraph.spanningCoe_adj] at huv
    rcases huv with hC | hMuv
    · rw [cycleGraph_adj_iff_mod hn] at hC; rcases hC with h | h
      · rw [show u = v + 1 from Fin.ext (by rw [Fin.val_add, h1val]; exact h)]; exact hg_iff v
      · rw [show v = u + 1 from Fin.ext (by rw [Fin.val_add, h1val]; exact h)]
        have := hg_iff u; tauto
    · rw [show v = f u from (hm u).unique hMuv (hf_adj u)]; have := hf_iff u; tauto
  have hbip : H.IsBipartiteWith (S : Set (Fin n)) (S : Set (Fin n))ᶜ :=
    ⟨disjoint_compl_right, fun {u v} huv ↦ by
      by_cases hu : u ∈ S
      · exact .inl ⟨hu, (hflip huv).mp hu⟩
      · exact .inr ⟨hu, not_not.mp ((hflip huv).not.mp hu)⟩⟩
  exact hncol hbip.isBipartite

private def cycleMaxInvVal (n x : ℕ) : ℕ :=
  let t := n / 2
  if x = 0 then t + 1 else if x = t + 1 then 0
  else if x = t then 1 else if x = 1 then t
  else if x < t then x + t else x - t

private def cycleMaxColorVal (n x : ℕ) : ℕ :=
  let t := n / 2
  if x = 0 then 0 else if x = t then 0
  else if x < t then if x % 2 = 1 then 2 else 1
  else if (x - t) % 2 = 1 then 1 else 2

private theorem cycleMaxColorVal_lt (n x : ℕ) : cycleMaxColorVal n x < 3 := by
  dsimp [cycleMaxColorVal]; split_ifs <;> omega

private theorem cycleMaxColorVal_eq {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (x = 0 → cycleMaxColorVal n x = 0) ∧ (x = n / 2 → cycleMaxColorVal n x = 0) ∧
    (0 < x → x < n / 2 → cycleMaxColorVal n x = if x % 2 = 1 then 2 else 1) ∧
    (n / 2 < x → cycleMaxColorVal n x = if (x - n / 2) % 2 = 1 then 1 else 2) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  dsimp [cycleMaxColorVal]
  refine ⟨fun h ↦ ite_true_eq h, fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h2]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega)]

private theorem cycleMaxColorVal_adj_mod {n x y : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hx : x < n) (hmod : y = (x + 1) % n) : cycleMaxColorVal n x ≠ cycleMaxColorVal n y := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hX := cycleMaxColorVal_eq (x := x) hn heven; have hY := cycleMaxColorVal_eq (x := y) hn heven
  by_cases hlt : x + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hmod; subst hmod
    by_cases h0 : x = 0
    · rw [hX.1 h0, hY.2.2.1 (by omega) (by omega)]; split_ifs <;> decide
    by_cases hxt : x + 1 = n / 2
    · rw [hX.2.2.1 (by omega) (by omega), hY.2.1 hxt]; split_ifs <;> decide
    by_cases ht : x = n / 2
    · rw [hX.2.1 ht, hY.2.2.2 (by omega)]; split_ifs <;> decide
    by_cases hlt_t : x < n / 2
    · rw [hX.2.2.1 (by omega) hlt_t, hY.2.2.1 (by omega) (by omega)]; split_ifs <;> omega
    · rw [hX.2.2.2 (by omega), hY.2.2.2 (by omega)]; split_ifs <;> omega
  · rw [show x + 1 = n by omega, Nat.mod_self] at hmod; subst hmod
    rw [hX.2.2.2 (by omega), hY.1 rfl]; split_ifs <;> decide

private theorem cycleMaxInvVal_eq_of_ge6 {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (x = 0 → cycleMaxInvVal n x = n / 2 + 1) ∧ (x = n / 2 + 1 → cycleMaxInvVal n x = 0) ∧
    (x = n / 2 → cycleMaxInvVal n x = 1) ∧ (x = 1 → cycleMaxInvVal n x = n / 2) ∧
    (x ≠ 0 → x ≠ n / 2 + 1 → x ≠ n / 2 → x ≠ 1 →
      cycleMaxInvVal n x = if x < n / 2 then x + n / 2 else x - n / 2) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  dsimp [cycleMaxInvVal]
  refine ⟨fun h ↦ ite_true_eq h, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h0 ht1 ht h1 ↦ ?_⟩
  · rw [ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega), ite_true_eq h]
  · rw [ite_false_eq h0, ite_false_eq ht1, ite_false_eq ht, ite_false_eq h1]

private theorem cycleMaxInvVal_spec {n x : ℕ} (hn : 6 ≤ n) (heven : Even n) (hx : x < n) :
    cycleMaxInvVal n x < n ∧ cycleMaxInvVal n (cycleMaxInvVal n x) = x ∧
    (x ≠ cycleMaxInvVal n x ∧ (cycleMaxInvVal n x + 1) % n ≠ x ∧
      (x + 1) % n ≠ cycleMaxInvVal n x) ∧
    cycleMaxColorVal n x ≠ cycleMaxColorVal n (cycleMaxInvVal n x) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hL := cycleMaxInvVal_eq_of_ge6 (x := x) hn heven
  have eval : ∀ {y : ℕ}, (y = 0 → cycleMaxInvVal n y = n / 2 + 1) ∧ _ :=
    fun {y} ↦ cycleMaxInvVal_eq_of_ge6 (x := y) hn heven
  have hC : ∀ {y : ℕ}, (y = 0 → cycleMaxColorVal n y = 0) ∧ _ :=
    fun {y} ↦ cycleMaxColorVal_eq (x := y) hn heven
  by_cases h0 : x = 0
  · subst h0; rw [hL.1 rfl, eval.2.1 rfl, hC.1 rfl, hC.2.2.2 (by omega)]
    exact ⟨by omega, rfl, ⟨by omega, succ_mod_ne (by omega) (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> decide⟩
  by_cases ht1 : x = n / 2 + 1
  · rw [hL.2.1 ht1, eval.1 rfl, hC.2.2.2 (by omega), hC.1 rfl]
    exact ⟨by omega, ht1.symm, ⟨by omega, succ_mod_ne (by omega) (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> decide⟩
  by_cases ht : x = n / 2
  · rw [hL.2.2.1 ht, eval.2.2.2.1 rfl, hC.2.1 ht, hC.2.2.1 (by omega) (by omega)]
    exact ⟨by omega, ht.symm, ⟨by omega, succ_mod_ne (by omega) (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> decide⟩
  by_cases h1 : x = 1
  · subst h1; rw [hL.2.2.2.1 rfl, eval.2.2.1 rfl, hC.2.2.1 (by omega) (by omega), hC.2.1 rfl]
    exact ⟨by omega, rfl, ⟨by omega, succ_mod_ne (by omega) (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> decide⟩
  rw [hL.2.2.2.2 h0 ht1 ht h1]
  by_cases hlt : x < n / 2
  · rw [ite_true_eq hlt]; have hy : x + n / 2 < n := by omega
    rw [eval.2.2.2.2 (by omega) (by omega) (by omega) (by omega), ite_false_eq (by omega),
      hC.2.2.1 (by omega) hlt, hC.2.2.2 (by omega), show x + n / 2 - n / 2 = x by omega]
    exact ⟨hy, by omega, ⟨by omega, succ_mod_ne hy (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> omega⟩
  · rw [ite_false_eq hlt]; have hy : x - n / 2 < n := by omega
    rw [eval.2.2.2.2 (by omega) (by omega) (by omega) (by omega), ite_true_eq (by omega),
      hC.2.2.2 (by omega), hC.2.2.1 (by omega) (by omega)]
    exact ⟨hy, by omega, ⟨by omega, succ_mod_ne hy (by omega) (by omega),
      succ_mod_ne hx (by omega) (by omega)⟩, by split_ifs <;> omega⟩

private def cycleMaxInv (n : ℕ) (hn : 6 ≤ n) (heven : Even n) (v : Fin n) : Fin n :=
  ⟨cycleMaxInvVal n v.val, (cycleMaxInvVal_spec hn heven v.isLt).1⟩

/-- For any even-order cycle of order `n ≥ 6`, the extended maximum chromatic sum is
`5 * n / 2 - 3`. -/
theorem extMaxChromaticSum_cycleGraph_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    extMaxChromaticSum (cycleGraph n) = 5 * n / 2 - 3 := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp heven
  have hadjM : ∀ v : Fin n, (cycleGraph n)ᶜ.Adj v (cycleMaxInv n hn heven v) := fun v ↦ by
    have hs := (cycleMaxInvVal_spec hn heven v.isLt).2.2.1
    rw [SimpleGraph.compl_adj, cycleGraph_adj_iff_mod (by omega)]
    exact ⟨fun heq ↦ hs.1 (congrArg Fin.val heq),
      fun h ↦ h.elim (fun h' ↦ hs.2.1 h'.symm) (fun h' ↦ hs.2.2 h'.symm)⟩
  let M₀ := matchingOfInvolution (cycleGraph n) (cycleMaxInv n hn heven)
    (fun v ↦ Fin.ext (cycleMaxInvVal_spec hn heven v.isLt).2.1) hadjM
  let H₀ := cycleGraph n ⊔ M₀.spanningCoe
  have hH₀ : IsCompleteDegreeExtension (cycleGraph n) H₀ :=
    isCompleteDegreeExtension_iff.mpr ⟨by simp; omega, by simp [heven], M₀,
      matchingOfInvolution_isPerfectMatching _ _ _ _, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH, hmax⟩ := exists_ext_eq_extMaxChromaticSum (hasExt_of hH₀)
    rw [← hmax]; obtain ⟨c, hc⟩ := exists_coloring_eq_maxChromaticSum H; rw [← hc]
    have hm : n - 1 + 1 = n := by omega
    have hconnC : (cycleGraph n).Connected := hm ▸ (connected_cycleGraph_add_one (n := n - 1))
    rcases ext_three_colorable_and_chi_cases hH hconnC
      (fun v ↦ cycleGraph_degree_le_two (by omega) v) (by simp; omega) with h2 | ⟨h3, _⟩
    · have hle : coloringSum c ≤ n * 2 := by simpa [Fintype.card_fin, h2] using coloringSum_le c
      omega
    · have hncol : ¬ H.Colorable 2 := fun hcol2 ↦ by
        have hle2 : H.chromaticNumber.toNat ≤ 2 :=
          ENat.toNat_le_of_le_natCast hcol2.chromaticNumber_le
        omega
      rw [← coloringSum_recolorFin h3 c]; let c' := recolorFin h3 c
      change coloringSum c' ≤ 5 * n / 2 - 3; rw [coloringSum_three_eq c']
      have htot := sum_colorClassCard_three c'; rw [Fintype.card_fin] at htot
      have hc1 : 2 * colorClassCard c' 1 < n :=
        two_mul_card_lt_of_isIndepSet_of_not_colorable_two (by omega) hH hncol
          (colorClass_isIndepSet c' 1)
      have hc2 : 2 * colorClassCard c' 2 < n :=
        two_mul_card_lt_of_isIndepSet_of_not_colorable_two (by omega) hH hncol
          (colorClass_isIndepSet c' 2)
      omega
  · let c₀ : H₀.Coloring (Fin 3) :=
      Coloring.mk (fun v ↦ ⟨cycleMaxColorVal n v.val, cycleMaxColorVal_lt n v.val⟩)
        fun {u v} huv ↦ by
        rcases huv with hC | hM
        · rw [cycleGraph_adj_iff_mod (by omega)] at hC; rcases hC with h | h
          · exact Fin.ne_of_val_ne (cycleMaxColorVal_adj_mod hn heven v.isLt h).symm
          · exact Fin.ne_of_val_ne (cycleMaxColorVal_adj_mod hn heven u.isLt h)
        · change v = cycleMaxInv n hn heven u at hM; subst hM
          exact Fin.ne_of_val_ne (cycleMaxInvVal_spec hn heven u.isLt).2.2.2
    let t := n / 2
    have hadj_C : ∀ a b : Fin n, a.val + 1 = b.val → H₀.Adj a b := fun a b hab ↦
      .inl ((cycleGraph_adj_iff_mod (by omega)).mpr
        (.inr (by rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; exact hab.symm)))
    have h2_t2 : H₀.Adj ⟨2, by omega⟩ ⟨t + 2, by omega⟩ := .inr (Fin.ext (by
      change t + 2 = cycleMaxInvVal n 2
      have h2eq := (cycleMaxInvVal_eq_of_ge6 (x := 2) hn heven).2.2.2.2
        (by omega) (by omega) (by omega) (by omega)
      rw [h2eq, ite_true_eq (by omega)]; exact Nat.add_comm _ _))
    have ht1_0 : H₀.Adj ⟨t + 1, by omega⟩ ⟨0, by omega⟩ := .inr (Fin.ext (by
      change 0 = cycleMaxInvVal n (t + 1)
      exact ((cycleMaxInvVal_eq_of_ge6 (x := t + 1) hn heven).2.1 rfl).symm))
    let w5 : H₀.Walk ⟨2, by omega⟩ ⟨2, by omega⟩ :=
      Walk.cons h2_t2 (Walk.cons (hadj_C ⟨t + 1, by omega⟩ ⟨t + 2, by omega⟩ rfl).symm
        (Walk.cons ht1_0 (Walk.cons (hadj_C ⟨0, by omega⟩ ⟨1, by omega⟩ rfl)
          (Walk.cons (hadj_C ⟨1, by omega⟩ ⟨2, by omega⟩ rfl) Walk.nil))))
    have hchi_ge3 : 3 ≤ H₀.chromaticNumber :=
      Walk.three_le_chromaticNumber_of_odd_loop w5 (show Odd w5.length from ⟨2, rfl⟩)
    have hchi_nat : H₀.chromaticNumber.toNat = 3 := by
      simp [le_antisymm c₀.colorable.chromaticNumber_le hchi_ge3]
    have hsum : coloringSum c₀ = 5 * n / 2 - 3 := by
      let g : Fin (t + t) ≃ Fin n := finCongr (by omega)
      have hpair : coloringSum c₀ = ∑ k : Fin t,
          (((c₀ (g (Fin.castAdd t k))).val + 1) + ((c₀ (g (Fin.natAdd t k))).val + 1)) := by
        rw [coloringSum_def, ← Fintype.sum_equiv g _ _ (fun _ ↦ rfl),
          Fin.sum_univ_add, ← Finset.sum_add_distrib]
      have hterm : ∀ k : Fin t, (((c₀ (g (Fin.castAdd t k))).val + 1) +
          ((c₀ (g (Fin.natAdd t k))).val + 1)) + (if k = ⟨0, by omega⟩ then 3 else 0) = 5 := by
        intro k
        have hl : (g (Fin.castAdd t k)).val = k.val := rfl
        have hr : (g (Fin.natAdd t k)).val = t + k.val := by simp [g, Nat.add_comm]
        change cycleMaxColorVal n (g (Fin.castAdd t k)).val + 1 +
          (cycleMaxColorVal n (g (Fin.natAdd t k)).val + 1) + _ = 5
        rw [hl, hr]
        by_cases hk : k = ⟨0, by omega⟩
        · have hk0 : k.val = 0 := congrArg Fin.val hk
          rw [ite_true_eq hk, hk0, (cycleMaxColorVal_eq (x := 0) hn heven).1 rfl,
            (cycleMaxColorVal_eq (x := t + 0) hn heven).2.1 rfl]
        · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
          rw [ite_false_eq hk, (cycleMaxColorVal_eq (x := k.val) hn heven).2.2.1 (by omega) k.isLt,
            (cycleMaxColorVal_eq (x := t + k.val) hn heven).2.2.2 (by omega),
            show t + k.val - n / 2 = k.val by omega]
          split_ifs <;> decide
      have h5 : (∑ k : Fin t, (((c₀ (g (Fin.castAdd t k))).val + 1) +
            ((c₀ (g (Fin.natAdd t k))).val + 1) + (if k = ⟨0, by omega⟩ then 3 else 0))) =
          5 * t := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp [mul_comm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h5
      simp only [Finset.mem_univ, ↓reduceIte, ← hpair] at h5; omega
    refine le_trans ?_ (le_extMaxChromaticSum hH₀)
    rw [← hsum, ← coloringSum_recolorFin hchi_nat.symm c₀]; exact le_maxChromaticSum_of_coloring _

/-- Counterexample on `cycleGraph 8` refuting `5 * n / 2 - 1` when `n / 2` is even. -/
theorem thm3_8_even_t_counterexample_cycle8 :
    extMaxChromaticSum (cycleGraph 8) = 17 ∧ extMaxChromaticSum (cycleGraph 8) ≠ 5 * 8 / 2 - 1 := by
  have h := extMaxChromaticSum_cycleGraph_of_even (n := 8) (by omega) ⟨4, rfl⟩; omega

end

end Papers.arxiv_1602_03735
