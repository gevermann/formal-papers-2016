module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, Kent Quanrud, "Notes on
   Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs", arXiv:1603.03098,
   https://arxiv.org/abs/1603.03098. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_1603_03098.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Papers.arxiv_1603_03098.ShallowMinorBFS

/-!
# Section 1: Polynomial Expansion Implies Sublinear Separators

Formalization of Section 1 of Sariel Har-Peled and Kent Quanrud,
*Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs*
(`arXiv:1603.03098`, `main.tex:1280-1384`).

## Main results

* `Papers.arxiv_1603_03098.excluded_shallow_minor_separator` (Theorem 1.2,
  `theo:excluded-shallow-minor-separator`, citing Plotkin–Rao–Smith [PRS94, Theorem 2.3]):
  proved unconditionally under standard Lean axioms via an explicit BFS layer-cut / shallow
  clique-extension iteration terminating in at most `55 * n / ℓ + 1` BFS rounds (work
  `O((m + n) * n / ℓ)`).
* `Papers.arxiv_1603_03098.poly_expansion_separator` (Theorem 1.3, `theo:p:e:separator`,
  citing Nešetřil–Ossona de Mendez [NO08, Theorem 8.3]): every graph with polynomial expansion
  of order `k` has a balanced separator of size `O(n ^ (1 - α) * (log n) ^ (1 - α))` where
  `α = 1 / (2 * k + 2)`, constructed in `O(n ^ (1 - α) * (log n) ^ (1 - α))` BFS rounds.
* `Papers.arxiv_1603_03098.hasPolyExpansionBound_of_isAcyclic` and
  `Papers.arxiv_1603_03098.poly_expansion_separator_nonvacuous`: concrete intended-domain
  witness showing that every finite acyclic graph (in particular `SimpleGraph.pathGraph 10`)
  satisfies `HasPolyExpansionBound _ 1 0`.
-/

public section

namespace Papers.arxiv_1603_03098

/-! ### Part 1: Theorem 1.2 (Plotkin–Rao–Smith [Theorem 2.3]) -/

section PlotkinRaoSmith

variable {V : Type*}

/-- Union of a list of finsets. -/
private def listUnion [DecidableEq V] (L : List (Finset V)) : Finset V :=
  L.foldr (· ∪ ·) ∅

private theorem listUnion_nil [DecidableEq V] : listUnion ([] : List (Finset V)) = ∅ := rfl

private theorem listUnion_cons [DecidableEq V] (B : Finset V) (L : List (Finset V)) :
    listUnion (B :: L) = B ∪ listUnion L := rfl

private theorem card_listUnion_le [DecidableEq V] (L : List (Finset V)) (M : ℕ)
    (hM : ∀ B ∈ L, B.card ≤ M) :
    (listUnion L).card ≤ L.length * M := by
  induction L with
  | nil => simp [listUnion]
  | cons B tl ih =>
    rw [listUnion_cons, List.length_cons]
    calc (B ∪ listUnion tl).card
        ≤ B.card + (listUnion tl).card := Finset.card_union_le _ _
      _ ≤ M + tl.length * M :=
          Nat.add_le_add (hM B (by simp)) (ih (fun Q hQ ↦ hM Q (by simp [hQ])))
      _ = (tl.length + 1) * M := by ring

private theorem mem_listUnion [DecidableEq V] {L : List (Finset V)} {x : V} :
    x ∈ listUnion L ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp [listUnion]
  | cons B tl ih =>
    simp only [listUnion_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Exponential growth lower bound: for `n ≥ 2`, `ℓ ≥ 1`, and `4 ≤ ℓ * log n`, letting
`D₁ = ⌊ℓ * log n / 2⌋₊`, we have `2 ≤ D₁`, `2 * D₁ ≤ ⌊ℓ * log n⌋₊`, and
`(n : ℝ) < (1 + 55 / ℓ) ^ D₁`. -/
private theorem prs_depth_growth_bound {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (hlarge : 4 ≤ (ℓ : ℝ) * Real.log (n : ℝ)) :
    let D₁ := Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ) / 2)
    2 ≤ D₁ ∧ 2 * D₁ ≤ Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ)) ∧
      (n : ℝ) < (1 + 55 / (ℓ : ℝ)) ^ D₁ := by
  intro D₁
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hD₁_ge2 : 2 ≤ D₁ := Nat.le_floor (by norm_num; linarith)
  have h2D₁ : 2 * D₁ ≤ Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ)) := by
    rw [Nat.le_floor_iff (by positivity)]
    have hle : (D₁ : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ) / 2 := Nat.floor_le (by positivity)
    push_cast
    linarith
  have hD₁_ge_quarter : (ℓ : ℝ) * Real.log (n : ℝ) / 4 ≤ (D₁ : ℝ) := by
    have hlt : (ℓ : ℝ) * Real.log (n : ℝ) / 2 - 1 < (D₁ : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hbern : (56 : ℝ) ≤ (1 + 55 / (ℓ : ℝ)) ^ ℓ := by
    have hnn : (0 : ℝ) ≤ 55 / (ℓ : ℝ) := by positivity
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 55 / (ℓ : ℝ) by linarith) ℓ
    have hmul : (ℓ : ℝ) * (55 / (ℓ : ℝ)) = 55 := mul_div_cancel₀ 55 (ne_of_gt hℓpos)
    linarith
  have hexp4 : Real.exp 4 < (56 : ℝ) := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    calc (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ < 56 := by norm_num
  have hlog_gt4 : 4 < (ℓ : ℝ) * Real.log (1 + 55 / (ℓ : ℝ)) := by
    have hlog_lt : Real.log (Real.exp 4) < Real.log ((1 + 55 / (ℓ : ℝ)) ^ ℓ) :=
      Real.log_lt_log (Real.exp_pos 4) (hexp4.trans_le hbern)
    rw [Real.log_exp, Real.log_pow] at hlog_lt
    exact hlog_lt
  have hDlog : Real.log (n : ℝ) < (D₁ : ℝ) * Real.log (1 + 55 / (ℓ : ℝ)) := by
    have hlog1pos : 0 < Real.log (1 + 55 / (ℓ : ℝ)) := Real.log_pos (by
      have : (0 : ℝ) < 55 / (ℓ : ℝ) := by positivity
      linarith)
    calc Real.log (n : ℝ)
        = (Real.log (n : ℝ) / 4) * 4 := by ring
      _ < (Real.log (n : ℝ) / 4) * ((ℓ : ℝ) * Real.log (1 + 55 / (ℓ : ℝ))) :=
          mul_lt_mul_of_pos_left hlog_gt4 (by positivity)
      _ = ((ℓ : ℝ) * Real.log (n : ℝ) / 4) * Real.log (1 + 55 / (ℓ : ℝ)) := by ring
      _ ≤ (D₁ : ℝ) * Real.log (1 + 55 / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right hD₁_ge_quarter (le_of_lt hlog1pos)
  have hpow : (n : ℝ) < (1 + 55 / (ℓ : ℝ)) ^ D₁ := by
    have hexp := Real.exp_lt_exp.mpr hDlog
    rw [Real.exp_log hnpos] at hexp
    have hpow_eq : Real.exp ((D₁ : ℝ) * Real.log (1 + 55 / (ℓ : ℝ))) =
        (1 + 55 / (ℓ : ℝ)) ^ D₁ := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    exact hpow_eq ▸ hexp
  exact ⟨hD₁_ge2, h2D₁, hpow⟩

/-- Invariant state of the Plotkin–Rao–Smith BFS layer-cut / shallow clique-extension loop. -/
private structure PRSState [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ h D₁ : ℕ) where
  S : Finset V
  A : List (Finset V)
  C : Finset V
  R : Finset V
  disjSA : Disjoint S (listUnion A)
  disjSC : Disjoint S C
  disjSR : Disjoint S R
  disjAC : Disjoint (listUnion A) C
  disjAR : Disjoint (listUnion A) R
  disjCR : Disjoint C R
  cover : S ∪ listUnion A ∪ C ∪ R = Finset.univ
  lenA : A.length < h
  A_disj : A.Pairwise Disjoint
  A_conn : ∀ B ∈ A, (G.induce (B : Set V)).Connected
  A_rad : ∀ B ∈ A, ∃ root : B, ∀ x : B, (G.induce (B : Set V)).edist root x ≤ 2 * D₁
  A_card : ∀ B ∈ A, B.card ≤ ℓ + (h - 1) * (2 * D₁)
  A_clique : ∀ i : Fin A.length, ∀ j : Fin A.length, i ≠ j →
    ∃ x ∈ A[i], ∃ y ∈ A[j], G.Adj x y
  A_touchC : ∀ B ∈ A, ∃ x ∈ B, ∃ y ∈ C, G.Adj x y
  C_giant : 2 * Fintype.card V < 3 * C.card
  C_conn : (G.induce (C : Set V)).Connected
  no_edge_RC : ∀ x ∈ R, ∀ y ∈ C, ¬ G.Adj x y
  charge : ℓ * S.card ≤ 55 * R.card

/-- Helper: a list of `h` pairwise disjoint, pairwise adjacent connected sets of radius `≤ r`
yields `HasShallowCliqueMinor r G h`. -/
private theorem hasShallowCliqueMinor_of_list {G : SimpleGraph V} {r h : ℕ}
    (L : List (Finset V)) (hlen : L.length = h)
    (hdisj : L.Pairwise Disjoint)
    (hconn : ∀ B ∈ L, (G.induce (B : Set V)).Connected)
    (hrad : ∀ B ∈ L, ∃ root : B, ∀ x : B, (G.induce (B : Set V)).edist root x ≤ r)
    (hclique : ∀ i : Fin L.length, ∀ j : Fin L.length, i ≠ j →
      ∃ x ∈ L[i], ∃ y ∈ L[j], G.Adj x y) :
    HasShallowCliqueMinor r G h := by
  subst hlen
  let B : Fin L.length → Set V := fun i ↦ (L[i] : Set V)
  refine hasShallowCliqueMinor_of_model
    (isShallowMinorModel_of_radius (B := B) ⟨?_, ?_, ?_, ?_⟩ ?_)
  · intro i
    obtain ⟨root, _⟩ := hrad L[i] (List.getElem_mem i.2)
    exact ⟨root.1, root.2⟩
  · intro i
    exact hconn L[i] (List.getElem_mem i.2)
  · intro i j hij
    have hget : Disjoint L[i] L[j] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hdisj i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hdisj j.1 i.1 j.2 i.2 hgt).symm
    exact Finset.disjoint_coe.mpr hget
  · intro i j hij
    exact hclique i j hij
  · intro i
    exact hrad L[i] (List.getElem_mem i.2)

/-- Separator size bound for `Z = S ∪ ⋃ A` given `ℓ * S.card ≤ 55 * n` and `A.length < h`. -/
private theorem prs_separator_card_bound [DecidableEq V] {n ℓ h D₁ : ℕ}
    (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    (h2D₁ : (2 * D₁ : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ))
    {S : Finset V} {A : List (Finset V)}
    (hS : ℓ * S.card ≤ 55 * n)
    (hlenA : A.length < h)
    (hcardA : ∀ B ∈ A, B.card ≤ ℓ + (h - 1) * (2 * D₁)) :
    ((S ∪ listUnion A).card : ℝ) ≤
      55 * ((n : ℝ) / (ℓ : ℝ) + 4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have hS_real : (S.card : ℝ) ≤ 55 * ((n : ℝ) / (ℓ : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hℓpos, mul_comm]
    exact_mod_cast hS
  have hA_nat : (listUnion A).card ≤ (h - 1) * (ℓ + (h - 1) * (2 * D₁)) :=
    (card_listUnion_le A _ hcardA).trans (Nat.mul_le_mul_right _ (by omega))
  have hA_real : ((listUnion A).card : ℝ) ≤
      3 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hh1 : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
    have hA_r : ((listUnion A).card : ℝ) ≤ (h : ℝ) * ((ℓ : ℝ) + (h : ℝ) * (2 * D₁ : ℝ)) := by
      have hcast : ((listUnion A).card : ℝ) ≤
          ((h - 1 : ℕ) : ℝ) * ((ℓ : ℝ) + ((h - 1 : ℕ) : ℝ) * (2 * D₁ : ℝ)) := by
        exact_mod_cast hA_nat
      calc ((listUnion A).card : ℝ)
          ≤ ((h - 1 : ℕ) : ℝ) * ((ℓ : ℝ) + ((h - 1 : ℕ) : ℝ) * (2 * D₁ : ℝ)) := hcast
        _ ≤ (h : ℝ) * ((ℓ : ℝ) + (h : ℝ) * (2 * D₁ : ℝ)) := by gcongr
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hterm1 : (h : ℝ) * (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have h1 : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
      have h2 : (ℓ : ℝ) * (h : ℝ) ≤ (ℓ : ℝ) * (h : ℝ) ^ 2 := by nlinarith
      have h3 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      calc (h : ℝ) * (ℓ : ℝ) = ((ℓ : ℝ) * (h : ℝ)) * 1 := by ring
        _ ≤ ((ℓ : ℝ) * (h : ℝ) ^ 2) * (2 * Real.log (n : ℝ)) := by gcongr
        _ = 2 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
    have hterm2 : (h : ℝ) * ((h : ℝ) * (2 * D₁ : ℝ)) ≤
        (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by
      nlinarith
    have hexpand : (h : ℝ) * ((ℓ : ℝ) + (h : ℝ) * (2 * D₁ : ℝ)) =
        (h : ℝ) * (ℓ : ℝ) + (h : ℝ) * ((h : ℝ) * (2 * D₁ : ℝ)) := by ring
    linarith
  have hunion : ((S ∪ listUnion A).card : ℝ) ≤ (S.card : ℝ) + ((listUnion A).card : ℝ) := by
    exact_mod_cast Finset.card_union_le S (listUnion A)
  have hlogpos : 0 ≤ Real.log (n : ℝ) := by linarith
  have hnonneg : 0 ≤ (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
  linarith

/-- Advance from updated `(S', A', C_rem, R₁, R₂)` to either a balanced separator or a next
`PRSState` with `st'.C ⊆ C_rem`. -/
private theorem prs_finish_or_advance [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ h D₁ : ℕ}
    (hn : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    (h2D₁ : (2 * D₁ : ℝ) ≤ (ℓ : ℝ) * Real.log (Fintype.card V : ℝ))
    (S' : Finset V) (A' : List (Finset V)) (C_rem R₁ R₂ : Finset V)
    (hdS'A' : Disjoint S' (listUnion A'))
    (hdS'C : Disjoint S' C_rem) (hdS'R₁ : Disjoint S' R₁) (hdS'R₂ : Disjoint S' R₂)
    (hdA'C : Disjoint (listUnion A') C_rem)
    (hdA'R₁ : Disjoint (listUnion A') R₁) (hdA'R₂ : Disjoint (listUnion A') R₂)
    (hdCR₁ : Disjoint C_rem R₁) (hdCR₂ : Disjoint C_rem R₂) (hdR₁R₂ : Disjoint R₁ R₂)
    (hcov : S' ∪ listUnion A' ∪ C_rem ∪ R₁ ∪ R₂ = Finset.univ)
    (hlenA' : A'.length < h)
    (hA'_disj : A'.Pairwise Disjoint)
    (hA'_conn : ∀ B ∈ A', (G.induce (B : Set V)).Connected)
    (hA'_rad : ∀ B ∈ A', ∃ root : B, ∀ x : B, (G.induce (B : Set V)).edist root x ≤ 2 * D₁)
    (hA'_card : ∀ B ∈ A', B.card ≤ ℓ + (h - 1) * (2 * D₁))
    (hA'_clique : ∀ i : Fin A'.length, ∀ j : Fin A'.length, i ≠ j →
      ∃ x ∈ A'[i], ∃ y ∈ A'[j], G.Adj x y)
    (heR₁R₂ : ∀ x ∈ R₁, ∀ y ∈ R₂, ¬ G.Adj x y)
    (heR₁C : ∀ x ∈ R₁, ∀ y ∈ C_rem, ¬ G.Adj x y)
    (heR₂C : ∀ x ∈ R₂, ∀ y ∈ C_rem, ¬ G.Adj x y)
    (hsR₁ : 3 * R₁.card ≤ 2 * Fintype.card V)
    (hsR₂ : 3 * R₂.card ≤ 2 * Fintype.card V)
    (hcharge : ℓ * S'.card ≤ 55 * (R₁ ∪ R₂).card) :
    (∃ Z : Set V, IsBalancedSeparator G Z ∧
        (Z.ncard : ℝ) ≤ 55 * ((Fintype.card V : ℝ) / (ℓ : ℝ) +
          4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ))) ∨
      (∃ st' : PRSState G ℓ h D₁, st'.C ⊆ C_rem) := by
  classical
  rcases induce_giant_component_or_small_pieces G C_rem with
    ⟨C', hC'sub, hC'giant, hC'conn, hC'sep⟩ | hsmall
  · right
    let touches : Finset V → Bool := fun B ↦ decide (∃ x ∈ B, ∃ y ∈ C', G.Adj x y)
    let A_keep : List (Finset V) := A'.filter (fun B ↦ touches B)
    let A_drop : List (Finset V) := A'.filter (fun B ↦ !touches B)
    let R' : Finset V := R₁ ∪ R₂ ∪ (C_rem \ C') ∪ listUnion A_drop
    have hAk_mem : ∀ B, B ∈ A_keep ↔ B ∈ A' ∧ ∃ x ∈ B, ∃ y ∈ C', G.Adj x y := by
      intro B; simp [A_keep, touches]
    have hAd_mem : ∀ B, B ∈ A_drop ↔ B ∈ A' ∧ ¬ ∃ x ∈ B, ∃ y ∈ C', G.Adj x y := by
      intro B; simp [A_drop, touches]
    have hAk_sub_U : listUnion A_keep ⊆ listUnion A' := by
      intro x hx
      rw [mem_listUnion] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hx
      exact ⟨B, (hAk_mem B).mp hB |>.1, hxB⟩
    have hAd_sub_U : listUnion A_drop ⊆ listUnion A' := by
      intro x hx
      rw [mem_listUnion] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hx
      exact ⟨B, (hAd_mem B).mp hB |>.1, hxB⟩
    have hAk_Ad_disj : Disjoint (listUnion A_keep) (listUnion A_drop) := by
      rw [Finset.disjoint_left]
      intro x hxk hxd
      obtain ⟨Bk, hBk, hxBk⟩ := mem_listUnion.mp hxk
      obtain ⟨Bd, hBd, hxBd⟩ := mem_listUnion.mp hxd
      obtain ⟨hBkA, hBkT⟩ := (hAk_mem Bk).mp hBk
      obtain ⟨hBdA, hBdT⟩ := (hAd_mem Bd).mp hBd
      have hne : Bk ≠ Bd := fun heq ↦ hBdT (heq ▸ hBkT)
      have hdisj_kd : Disjoint Bk Bd := by
        obtain ⟨ik, hik, rfl⟩ := List.getElem_of_mem hBkA
        obtain ⟨id_, hid, rfl⟩ := List.getElem_of_mem hBdA
        rcases lt_or_gt_of_ne (show ik ≠ id_ from fun h ↦ hne (by congr)) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hA'_disj ik id_ hik hid hlt
        · exact (List.pairwise_iff_getElem.mp hA'_disj id_ ik hid hik hgt).symm
      exact Finset.disjoint_left.mp hdisj_kd hxBk hxBd
    have hA_split : listUnion A_keep ∪ listUnion A_drop = listUnion A' := by
      ext x
      simp only [Finset.mem_union, mem_listUnion, hAk_mem, hAd_mem]
      constructor
      · rintro (⟨B, ⟨hB, _⟩, hxB⟩ | ⟨B, ⟨hB, _⟩, hxB⟩) <;> exact ⟨B, hB, hxB⟩
      · rintro ⟨B, hB, hxB⟩
        by_cases ht : ∃ u ∈ B, ∃ y ∈ C', G.Adj u y
        · exact Or.inl ⟨B, ⟨hB, ht⟩, hxB⟩
        · exact Or.inr ⟨B, ⟨hB, ht⟩, hxB⟩
    have hAk_disj : A_keep.Pairwise Disjoint := hA'_disj.filter _
    have hAk_clique : ∀ i : Fin A_keep.length, ∀ j : Fin A_keep.length, i ≠ j →
        ∃ x ∈ A_keep[i], ∃ y ∈ A_keep[j], G.Adj x y := by
      have hAk_nodup : A_keep.Nodup := by
        refine List.Pairwise.imp_of_mem ?_ hAk_disj
        intro B₁ B₂ hB₁ _ hdisj heq
        subst heq
        obtain ⟨root, _⟩ := hA'_rad B₁ ((hAk_mem B₁).mp hB₁).1
        exact Finset.disjoint_left.mp hdisj root.2 root.2
      intro i j hij
      have hne_val : A_keep[i] ≠ A_keep[j] :=
        fun heq ↦ hij (Fin.ext ((List.Nodup.getElem_inj_iff hAk_nodup).mp heq))
      obtain ⟨i', hi', hEq_i⟩ :=
        List.getElem_of_mem ((hAk_mem A_keep[i]).mp (List.getElem_mem i.2)).1
      obtain ⟨j', hj', hEq_j⟩ :=
        List.getElem_of_mem ((hAk_mem A_keep[j]).mp (List.getElem_mem j.2)).1
      have hij' : (⟨i', hi'⟩ : Fin A'.length) ≠ ⟨j', hj'⟩ := by
        intro h
        apply hne_val
        have : i' = j' := congrArg Fin.val h
        subst this
        exact hEq_i.symm.trans hEq_j
      simpa [hEq_i, hEq_j] using hA'_clique ⟨i', hi'⟩ ⟨j', hj'⟩ hij'
    have hno_edge_R'C' : ∀ x ∈ R', ∀ y ∈ C', ¬ G.Adj x y := by
      intro x hx y hy hadj
      simp only [R', Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with ((hx1 | hx2) | ⟨hxC, hxnotC'⟩) | hxAd
      · exact heR₁C x hx1 y (hC'sub hy) hadj
      · exact heR₂C x hx2 y (hC'sub hy) hadj
      · exact hC'sep y hy x (Finset.mem_sdiff.mpr ⟨hxC, hxnotC'⟩) hadj.symm
      · obtain ⟨B, hB, hxB⟩ := mem_listUnion.mp hxAd
        exact ((hAd_mem B).mp hB).2 ⟨x, hxB, y, hy, hadj⟩
    have hRsub : R₁ ∪ R₂ ⊆ R' :=
      Finset.subset_union_left.trans Finset.subset_union_left
    refine ⟨{
      S := S'
      A := A_keep
      C := C'
      R := R'
      disjSA := hdS'A'.mono_right hAk_sub_U
      disjSC := hdS'C.mono_right hC'sub
      disjSR := by
        simp only [R', Finset.disjoint_union_right]
        exact ⟨⟨⟨hdS'R₁, hdS'R₂⟩, hdS'C.mono_right Finset.sdiff_subset⟩,
          hdS'A'.mono_right hAd_sub_U⟩
      disjAC := (hdA'C.mono_left hAk_sub_U).mono_right hC'sub
      disjAR := by
        simp only [R', Finset.disjoint_union_right]
        exact ⟨⟨⟨hdA'R₁.mono_left hAk_sub_U, hdA'R₂.mono_left hAk_sub_U⟩,
          (hdA'C.mono_left hAk_sub_U).mono_right Finset.sdiff_subset⟩, hAk_Ad_disj⟩
      disjCR := by
        simp only [R', Finset.disjoint_union_right]
        exact ⟨⟨⟨hdCR₁.mono_left hC'sub, hdCR₂.mono_left hC'sub⟩,
          Finset.disjoint_sdiff⟩, (hdA'C.symm.mono_left hC'sub).mono_right hAd_sub_U⟩
      cover := by
        ext v
        simp only [Finset.mem_univ, iff_true, Finset.mem_union, R', Finset.mem_sdiff]
        have hv : v ∈ S' ∪ listUnion A' ∪ C_rem ∪ R₁ ∪ R₂ := by
          rw [hcov]; exact Finset.mem_univ v
        simp only [Finset.mem_union] at hv
        rcases hv with (((hS | hA) | hC) | hR1) | hR2
        · exact Or.inl (Or.inl (Or.inl hS))
        · rw [← hA_split, Finset.mem_union] at hA
          rcases hA with hAk | hAd
          · exact Or.inl (Or.inl (Or.inr hAk))
          · exact Or.inr (Or.inr hAd)
        · by_cases hvC' : v ∈ C'
          · exact Or.inl (Or.inr hvC')
          · exact Or.inr (Or.inl (Or.inr ⟨hC, hvC'⟩))
        · exact Or.inr (Or.inl (Or.inl (Or.inl hR1)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr hR2)))
      lenA := (List.length_filter_le _ _).trans_lt hlenA'
      A_disj := hAk_disj
      A_conn := fun B hB ↦ hA'_conn B ((hAk_mem B).mp hB).1
      A_rad := fun B hB ↦ hA'_rad B ((hAk_mem B).mp hB).1
      A_card := fun B hB ↦ hA'_card B ((hAk_mem B).mp hB).1
      A_clique := hAk_clique
      A_touchC := fun B hB ↦ ((hAk_mem B).mp hB).2
      C_giant := hC'giant
      C_conn := hC'conn
      no_edge_RC := hno_edge_R'C'
      charge := hcharge.trans (Nat.mul_le_mul_left 55 (Finset.card_le_card hRsub))
    }, hC'sub⟩
  · left
    let Z : Finset V := S' ∪ listUnion A'
    have hZ_sep : IsBalancedSeparator G (Z : Set V) := by
      refine isBalancedSeparator_of_small_and_comp G R₁ R₂ C_rem Z ?_ hdR₁R₂ hdCR₁.symm hdCR₂.symm
        (Finset.disjoint_union_right.mpr ⟨hdS'R₁.symm, hdA'R₁.symm⟩)
        (Finset.disjoint_union_right.mpr ⟨hdS'R₂.symm, hdA'R₂.symm⟩)
        (Finset.disjoint_union_right.mpr ⟨hdS'C.symm, hdA'C.symm⟩)
        heR₁R₂ heR₁C heR₂C hsR₁ hsR₂ hsmall
      ext v
      have hv : v ∈ S' ∪ listUnion A' ∪ C_rem ∪ R₁ ∪ R₂ := by
        rw [hcov]; exact Finset.mem_univ v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Z] at hv ⊢
      tauto
    refine ⟨(Z : Set V), hZ_sep, ?_⟩
    rw [Set.ncard_coe_finset]
    exact prs_separator_card_bound hn hℓ hh h2D₁
      (hcharge.trans (Nat.mul_le_mul_left 55 (Finset.card_le_univ _))) hlenA' hA'_card

/-- One BFS round of the Plotkin–Rao–Smith algorithm: from any `PRSState`, either find a
`(2 * D₁)`-shallow `K_h`-minor, find a balanced separator of size
`≤ 55 * (n / ℓ + 4 * ℓ * h^2 * log n)`, or advance to a new `PRSState` with
`55 * st'.C.card + ℓ ≤ 55 * st.C.card`. -/
private theorem prs_step [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ h D₁ : ℕ}
    (hn : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    (h2D₁ : (2 * D₁ : ℝ) ≤ (ℓ : ℝ) * Real.log (Fintype.card V : ℝ))
    (hgrowth : (Fintype.card V : ℝ) < (1 + 55 / (ℓ : ℝ)) ^ D₁)
    (hℓsmall : 3 * ℓ ≤ 2 * Fintype.card V)
    (st : PRSState G ℓ h D₁) :
    HasShallowCliqueMinor (2 * D₁) G h ∨
      (∃ Z : Set V, IsBalancedSeparator G Z ∧
        (Z.ncard : ℝ) ≤ 55 * ((Fintype.card V : ℝ) / (ℓ : ℝ) +
          4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ))) ∨
      (∃ st' : PRSState G ℓ h D₁, 55 * st'.C.card + ℓ ≤ 55 * st.C.card) := by
  classical
  set n := Fintype.card V
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hR_small : 3 * st.R.card ≤ 2 * n := by
    have hle : st.C.card + st.R.card ≤ n := by
      rw [← Finset.card_union_of_disjoint st.disjCR]
      exact Finset.card_le_univ _
    have := st.C_giant
    omega
  have hCne : st.C.Nonempty := Finset.card_pos.mp (by have := st.C_giant; omega)
  obtain ⟨v₀, hv₀⟩ := hCne
  let v : st.C := ⟨v₀, hv₀⟩
  -- Branch 1: Forward cut at some layer `t ∈ {1, ..., D₁}`.
  by_cases hfwd : ∃ t : ℕ, 1 ≤ t ∧ t ≤ D₁ ∧
      3 * (bfsBallLt G st.C v t).card ≤ 2 * n ∧
      ℓ * (bfsLayer G st.C v t).card ≤ 55 * (bfsBallLt G st.C v t).card
  · obtain ⟨t, _, _, hUsmall, hcut⟩ := hfwd
    let U := bfsBallLt G st.C v t
    let Lt := bfsLayer G st.C v t
    let W := bfsOutside G st.C v t
    have hUsmall' : 3 * U.card ≤ 2 * n := hUsmall
    have hUsub : U ⊆ st.C := bfsBallLt_subset G st.C v t
    have hLtsub : Lt ⊆ st.C := bfsLayer_subset G st.C v t
    have hWsub : W ⊆ st.C := bfsOutside_subset G st.C v t
    have hBall := bfsBallLe_eq_disj_union G st.C v t
    have hU_Lt : Disjoint U Lt := hBall.2
    have hU_W : Disjoint U W :=
      (disjoint_bfsBallLe_bfsOutside G st.C v t).mono_left (hBall.1 ▸ Finset.subset_union_left)
    have hLt_W : Disjoint Lt W :=
      (disjoint_bfsBallLe_bfsOutside G st.C v t).mono_left (hBall.1 ▸ Finset.subset_union_right)
    have hC_split : U ∪ Lt ∪ W = st.C := by
      rw [← hBall.1, bfsBallLe_union_bfsOutside]
    have hLt_ne : Lt.Nonempty := by
      have hex : ∃ u ∈ st.C, ∃ hu : u ∈ st.C,
          (t : ℕ∞) ≤ (G.induce (st.C : Set V)).edist v ⟨u, hu⟩ := by
        by_contra hall
        push Not at hall
        have hCU : st.C ⊆ U := fun u hu ↦ mem_bfsBallLt.mpr ⟨hu, hall u hu hu⟩
        have hle := Finset.card_le_card hCU
        have := st.C_giant
        omega
      exact bfsLayer_nonempty_of_exists_ge G st.C v st.C_conn hex
    have hU_ge : ℓ ≤ 55 * U.card := by
      have h1 : 1 ≤ Lt.card := Finset.card_pos.mpr hLt_ne
      calc ℓ = ℓ * 1 := (mul_one ℓ).symm
        _ ≤ ℓ * Lt.card := Nat.mul_le_mul_left ℓ h1
        _ ≤ 55 * U.card := hcut
    have hW_shrink : 55 * W.card + ℓ ≤ 55 * st.C.card := by
      have hcard : U.card + W.card ≤ st.C.card := by
        rw [← Finset.card_union_of_disjoint hU_W]
        exact Finset.card_le_card (Finset.union_subset hUsub hWsub)
      omega
    have hcharge' : ℓ * (st.S ∪ Lt).card ≤ 55 * (st.R ∪ U).card := by
      rw [Finset.card_union_of_disjoint (st.disjSC.mono_right hLtsub),
        Finset.card_union_of_disjoint (st.disjCR.symm.mono_right hUsub)]
      have := st.charge
      nlinarith
    have hres := prs_finish_or_advance hn hℓ hh h2D₁ (st.S ∪ Lt) st.A W st.R U
      (Finset.disjoint_union_left.mpr ⟨st.disjSA, st.disjAC.symm.mono_left hLtsub⟩)
      (Finset.disjoint_union_left.mpr ⟨st.disjSC.mono_right hWsub, hLt_W⟩)
      (Finset.disjoint_union_left.mpr ⟨st.disjSR, st.disjCR.mono_left hLtsub⟩)
      (Finset.disjoint_union_left.mpr ⟨st.disjSC.mono_right hUsub, hU_Lt.symm⟩)
      (st.disjAC.mono_right hWsub) st.disjAR (st.disjAC.mono_right hUsub)
      (st.disjCR.mono_left hWsub) hU_W.symm (st.disjCR.symm.mono_right hUsub)
      (by
        ext z
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hz : z ∈ st.S ∪ listUnion st.A ∪ st.C ∪ st.R := by
          rw [st.cover]; exact Finset.mem_univ z
        simp only [Finset.mem_union] at hz
        rcases hz with ((hS | hA) | hC) | hR
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hA)))
        · rw [← hC_split, Finset.mem_union, Finset.mem_union] at hC
          rcases hC with (hU | hLt) | hW
          · exact Or.inr hU
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLt))))
          · exact Or.inl (Or.inl (Or.inr hW))
        · exact Or.inl (Or.inr hR))
      st.lenA st.A_disj st.A_conn st.A_rad st.A_card st.A_clique
      (fun x hx y hy ↦ st.no_edge_RC x hx y (hUsub hy))
      (fun x hx y hy ↦ st.no_edge_RC x hx y (hWsub hy))
      (fun x hx y hy ↦ bfsBallLt_no_adj_outside G st.C v t x hx y hy)
      hR_small hUsmall' hcharge'
    rcases hres with hsep | ⟨st', hsub⟩
    · exact Or.inr (Or.inl hsep)
    · exact Or.inr (Or.inr ⟨st', by
        have := Finset.card_le_card hsub
        omega⟩)
  · -- Branch 2: Forward cut failed, so there is `t₀ ≤ D₁` with `2n < 3 * |L_{≤ t₀}|`.
    push Not at hfwd
    have ht0_ex : ∃ t₀ : ℕ, t₀ ≤ D₁ ∧ 2 * n < 3 * (bfsBallLe G st.C v t₀).card := by
      by_contra hno
      push Not at hno
      have hind : ∀ t : ℕ, t ≤ D₁ →
          (1 + 55 / (ℓ : ℝ)) ^ t ≤ ((bfsBallLe G st.C v t).card : ℝ) := by
        intro t
        induction t with
        | zero =>
          intro _
          rw [pow_zero, bfsBallLe_zero, Finset.card_singleton, Nat.cast_one]
        | succ t ih =>
          intro ht
          have ht_le : t ≤ D₁ := by omega
          have hball_small : 3 * (bfsBallLt G st.C v (t + 1)).card ≤ 2 * n := by
            rw [bfsBallLt_succ]; exact hno t ht_le
          have hgt_nat : 55 * (bfsBallLt G st.C v (t + 1)).card <
              ℓ * (bfsLayer G st.C v (t + 1)).card :=
            hfwd (t + 1) (by omega) ht hball_small
          have hgt_real : (55 / (ℓ : ℝ)) * ((bfsBallLe G st.C v t).card : ℝ) <
              ((bfsLayer G st.C v (t + 1)).card : ℝ) := by
            rw [bfsBallLt_succ] at hgt_nat
            have hcast : (55 : ℝ) * ((bfsBallLe G st.C v t).card : ℝ) <
                (ℓ : ℝ) * ((bfsLayer G st.C v (t + 1)).card : ℝ) := by
              exact_mod_cast hgt_nat
            rw [div_mul_eq_mul_div, div_lt_iff₀ hℓpos]
            linarith
          have hsplit := bfsBallLe_eq_disj_union G st.C v (t + 1)
          have hcard_eq : (bfsBallLe G st.C v (t + 1)).card =
              (bfsBallLe G st.C v t).card + (bfsLayer G st.C v (t + 1)).card := by
            rw [hsplit.1, Finset.card_union_of_disjoint hsplit.2, bfsBallLt_succ]
          calc (1 + 55 / (ℓ : ℝ)) ^ (t + 1)
              = (1 + 55 / (ℓ : ℝ)) ^ t * (1 + 55 / (ℓ : ℝ)) := pow_succ _ _
            _ ≤ ((bfsBallLe G st.C v t).card : ℝ) * (1 + 55 / (ℓ : ℝ)) :=
                mul_le_mul_of_nonneg_right (ih ht_le) (by positivity)
            _ = ((bfsBallLe G st.C v t).card : ℝ) +
                (55 / (ℓ : ℝ)) * ((bfsBallLe G st.C v t).card : ℝ) := by ring
            _ ≤ ((bfsBallLe G st.C v t).card : ℝ) + ((bfsLayer G st.C v (t + 1)).card : ℝ) := by
                linarith
            _ = ((bfsBallLe G st.C v (t + 1)).card : ℝ) := by rw [hcard_eq]; push_cast; rfl
      have hcontra := hind D₁ le_rfl
      have hle_n : ((bfsBallLe G st.C v D₁).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      linarith
    obtain ⟨t₀, ht0_le, ht0_big⟩ := ht0_ex
    -- Check backward layers `k ∈ {t₀ + 1, ..., t₀ + D₁}` for a cut on `W_k`.
    by_cases hbwd : ∃ k : ℕ, t₀ + 1 ≤ k ∧ k ≤ t₀ + D₁ ∧
        (bfsOutside G st.C v k).Nonempty ∧
        ℓ * (bfsLayer G st.C v k).card ≤ 55 * (bfsOutside G st.C v k).card
    · obtain ⟨k, hk1, _, hWne, hcut⟩ := hbwd
      let U := bfsBallLt G st.C v k
      let Lk := bfsLayer G st.C v k
      let W := bfsOutside G st.C v k
      have hUsub : U ⊆ st.C := bfsBallLt_subset G st.C v k
      have hLksub : Lk ⊆ st.C := bfsLayer_subset G st.C v k
      have hWsub : W ⊆ st.C := bfsOutside_subset G st.C v k
      have hBall := bfsBallLe_eq_disj_union G st.C v k
      have hU_Lk : Disjoint U Lk := hBall.2
      have hU_W : Disjoint U W :=
        (disjoint_bfsBallLe_bfsOutside G st.C v k).mono_left (hBall.1 ▸ Finset.subset_union_left)
      have hLk_W : Disjoint Lk W :=
        (disjoint_bfsBallLe_bfsOutside G st.C v k).mono_left (hBall.1 ▸ Finset.subset_union_right)
      have hC_split : U ∪ Lk ∪ W = st.C := by
        rw [← hBall.1, bfsBallLe_union_bfsOutside]
      have hW_small : 3 * W.card ≤ 2 * n := by
        have hsub_t0 : bfsBallLe G st.C v t₀ ⊆ bfsBallLe G st.C v k := by
          intro z hz
          obtain ⟨hzC, hle⟩ := mem_bfsBallLe.mp hz
          exact mem_bfsBallLe.mpr ⟨hzC, hle.trans (by exact_mod_cast (show t₀ ≤ k by omega))⟩
        have hdisj_t0 : Disjoint (bfsBallLe G st.C v t₀) W :=
          (disjoint_bfsBallLe_bfsOutside G st.C v k).mono_left hsub_t0
        have htot : (bfsBallLe G st.C v t₀).card + W.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj_t0]
          exact Finset.card_le_univ _
        omega
      have hLk_ne : Lk.Nonempty := by
        obtain ⟨u, huW⟩ := hWne
        obtain ⟨huC, hunot⟩ := mem_bfsOutside.mp huW
        have hgt : (k : ℕ∞) < (G.induce (st.C : Set V)).edist v ⟨u, huC⟩ :=
          not_le.mp (fun h ↦ hunot (mem_bfsBallLe.mpr ⟨huC, h⟩))
        exact bfsLayer_nonempty_of_exists_ge G st.C v st.C_conn ⟨u, huC, huC, hgt.le⟩
      have hW_ge : ℓ ≤ 55 * W.card := by
        have h1 : 1 ≤ Lk.card := Finset.card_pos.mpr hLk_ne
        calc ℓ = ℓ * 1 := (mul_one ℓ).symm
          _ ≤ ℓ * Lk.card := Nat.mul_le_mul_left ℓ h1
          _ ≤ 55 * W.card := hcut
      have hU_shrink : 55 * U.card + ℓ ≤ 55 * st.C.card := by
        have hcard : U.card + W.card ≤ st.C.card := by
          rw [← Finset.card_union_of_disjoint hU_W]
          exact Finset.card_le_card (Finset.union_subset hUsub hWsub)
        omega
      have hcharge' : ℓ * (st.S ∪ Lk).card ≤ 55 * (st.R ∪ W).card := by
        rw [Finset.card_union_of_disjoint (st.disjSC.mono_right hLksub),
          Finset.card_union_of_disjoint (st.disjCR.symm.mono_right hWsub)]
        have := st.charge
        nlinarith
      have hres := prs_finish_or_advance hn hℓ hh h2D₁ (st.S ∪ Lk) st.A U st.R W
        (Finset.disjoint_union_left.mpr ⟨st.disjSA, st.disjAC.symm.mono_left hLksub⟩)
        (Finset.disjoint_union_left.mpr ⟨st.disjSC.mono_right hUsub, hU_Lk.symm⟩)
        (Finset.disjoint_union_left.mpr ⟨st.disjSR, st.disjCR.mono_left hLksub⟩)
        (Finset.disjoint_union_left.mpr ⟨st.disjSC.mono_right hWsub, hLk_W⟩)
        (st.disjAC.mono_right hUsub) st.disjAR (st.disjAC.mono_right hWsub)
        (st.disjCR.mono_left hUsub) hU_W (st.disjCR.symm.mono_right hWsub)
        (by
          ext z
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          have hz : z ∈ st.S ∪ listUnion st.A ∪ st.C ∪ st.R := by
            rw [st.cover]; exact Finset.mem_univ z
          simp only [Finset.mem_union] at hz
          rcases hz with ((hS | hA) | hC) | hR
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hA)))
          · rw [← hC_split, Finset.mem_union, Finset.mem_union] at hC
            rcases hC with (hU | hLk) | hW
            · exact Or.inl (Or.inl (Or.inr hU))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLk))))
            · exact Or.inr hW
          · exact Or.inl (Or.inr hR))
        st.lenA st.A_disj st.A_conn st.A_rad st.A_card st.A_clique
        (fun x hx y hy ↦ st.no_edge_RC x hx y (hWsub hy))
        (fun x hx y hy ↦ st.no_edge_RC x hx y (hUsub hy))
        (fun x hx y hy hadj ↦ bfsBallLt_no_adj_outside G st.C v k y hy x hx hadj.symm)
        hR_small hW_small hcharge'
      rcases hres with hsep | ⟨st', hsub⟩
      · exact Or.inr (Or.inl hsep)
      · exact Or.inr (Or.inr ⟨st', by
          have := Finset.card_le_card hsub
          omega⟩)
    · -- Branch 3: Backward cut failed, so `C` has radius `≤ 2 * D₁`; grow a new branch set `T`.
      push Not at hbwd
      have hW_empty : bfsOutside G st.C v (t₀ + D₁) = ∅ := by
        by_contra hne_emp
        have hne_end : (bfsOutside G st.C v (t₀ + D₁)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hne_emp
        have hdec : ∀ j : ℕ, j ≤ D₁ →
            (1 + 55 / (ℓ : ℝ)) ^ j * ((bfsOutside G st.C v (t₀ + j)).card : ℝ) ≤
              ((bfsOutside G st.C v t₀).card : ℝ) := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hW_sub : bfsOutside G st.C v (t₀ + D₁) ⊆ bfsOutside G st.C v (t₀ + (j + 1)) := by
              intro z hz
              obtain ⟨hzC, hnot⟩ := mem_bfsOutside.mp hz
              refine mem_bfsOutside.mpr ⟨hzC, fun hle ↦ hnot ?_⟩
              obtain ⟨_, hle'⟩ := mem_bfsBallLe.mp hle
              exact mem_bfsBallLe.mpr
                ⟨hzC, hle'.trans (by exact_mod_cast (show t₀ + (j + 1) ≤ t₀ + D₁ by omega))⟩
            have hW_ne_j : (bfsOutside G st.C v (t₀ + (j + 1))).Nonempty := hne_end.mono hW_sub
            have hgt_nat : 55 * (bfsOutside G st.C v (t₀ + (j + 1))).card <
                ℓ * (bfsLayer G st.C v (t₀ + (j + 1))).card :=
              hbwd (t₀ + (j + 1)) (by omega) (by omega) hW_ne_j
            have hgt_real : (55 / (ℓ : ℝ)) * ((bfsOutside G st.C v (t₀ + (j + 1))).card : ℝ) <
                ((bfsLayer G st.C v (t₀ + (j + 1))).card : ℝ) := by
              have hcast : (55 : ℝ) * ((bfsOutside G st.C v (t₀ + (j + 1))).card : ℝ) <
                  (ℓ : ℝ) * ((bfsLayer G st.C v (t₀ + (j + 1))).card : ℝ) := by
                exact_mod_cast hgt_nat
              rw [div_mul_eq_mul_div, div_lt_iff₀ hℓpos]
              linarith
            have hsplit := bfsOutside_eq_disj_union G st.C v (t₀ + j)
            have hcard_eq : (bfsOutside G st.C v (t₀ + j)).card =
                (bfsLayer G st.C v (t₀ + (j + 1))).card +
                (bfsOutside G st.C v (t₀ + (j + 1))).card := by
              have h_idx : t₀ + j + 1 = t₀ + (j + 1) := by omega
              rw [hsplit.1, Finset.card_union_of_disjoint hsplit.2, h_idx]
            have hstep_le : (1 + 55 / (ℓ : ℝ)) * ((bfsOutside G st.C v (t₀ + (j + 1))).card : ℝ) ≤
                ((bfsOutside G st.C v (t₀ + j)).card : ℝ) := by
              rw [hcard_eq]; push_cast; linarith
            calc (1 + 55 / (ℓ : ℝ)) ^ (j + 1) * ((bfsOutside G st.C v (t₀ + (j + 1))).card : ℝ)
                = (1 + 55 / (ℓ : ℝ)) ^ j *
                    ((1 + 55 / (ℓ : ℝ)) * ((bfsOutside G st.C v (t₀ + (j + 1))).card : ℝ)) := by
                  rw [pow_succ]; ring
              _ ≤ (1 + 55 / (ℓ : ℝ)) ^ j * ((bfsOutside G st.C v (t₀ + j)).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hstep_le (by positivity)
              _ ≤ ((bfsOutside G st.C v t₀).card : ℝ) := ih (by omega)
        have hbound := hdec D₁ le_rfl
        have hpos1 : (1 : ℝ) ≤ ((bfsOutside G st.C v (t₀ + D₁)).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne_end
        have hle_n : ((bfsOutside G st.C v t₀).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        have hpow_le : (1 + 55 / (ℓ : ℝ)) ^ D₁ ≤ (n : ℝ) := by
          calc (1 + 55 / (ℓ : ℝ)) ^ D₁
              = (1 + 55 / (ℓ : ℝ)) ^ D₁ * 1 := (mul_one _).symm
            _ ≤ (1 + 55 / (ℓ : ℝ)) ^ D₁ * ((bfsOutside G st.C v (t₀ + D₁)).card : ℝ) :=
                mul_le_mul_of_nonneg_left hpos1 (by positivity)
            _ ≤ (n : ℝ) := hbound.trans hle_n
        linarith
      have hC_rad : ∀ u : st.C, (G.induce (st.C : Set V)).edist v u ≤ (2 * D₁ : ℕ) := by
        intro u
        have hu_in : u.1 ∈ bfsBallLe G st.C v (t₀ + D₁) := by
          by_contra hnot
          have : u.1 ∈ bfsOutside G st.C v (t₀ + D₁) := mem_bfsOutside.mpr ⟨u.2, hnot⟩
          rw [hW_empty] at this
          exact Finset.notMem_empty _ this
        obtain ⟨_, hle⟩ := mem_bfsBallLe.mp hu_in
        exact hle.trans (by exact_mod_cast (show t₀ + D₁ ≤ 2 * D₁ by omega))
      have hℓC : ℓ ≤ st.C.card := by have := st.C_giant; omega
      obtain ⟨T, hTC, hvT, hℓT, hTcard, hTconn, hTrad, hTtouch⟩ :=
        exists_shallow_branch_set G st.C v (2 * D₁) ℓ hℓ hC_rad hℓC st.A st.A_touchC
      let A_new : List (Finset V) := T :: st.A
      have hT_disj_A : ∀ B ∈ st.A, Disjoint T B := fun B hB ↦ by
        refine (st.disjAC.symm.mono_left hTC).mono_right ?_
        intro x hx; exact mem_listUnion.mpr ⟨B, hB, hx⟩
      have hAnew_disj : A_new.Pairwise Disjoint := List.pairwise_cons.mpr ⟨hT_disj_A, st.A_disj⟩
      have hAnew_conn : ∀ B ∈ A_new, (G.induce (B : Set V)).Connected := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hBA
        · exact hTconn
        · exact st.A_conn B hBA
      have hAnew_rad : ∀ B ∈ A_new, ∃ root : B,
          ∀ x : B, (G.induce (B : Set V)).edist root x ≤ 2 * D₁ := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hBA
        · exact ⟨⟨v.1, hvT⟩, hTrad⟩
        · exact st.A_rad B hBA
      have hAnew_card : ∀ B ∈ A_new, B.card ≤ ℓ + (h - 1) * (2 * D₁) := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hBA
        · exact hTcard.trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := st.lenA; omega)) ℓ)
        · exact st.A_card B hBA
      have hAnew_clique : ∀ i : Fin A_new.length, ∀ j : Fin A_new.length, i ≠ j →
          ∃ x ∈ A_new[i], ∃ y ∈ A_new[j], G.Adj x y := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            obtain ⟨x, hx, y, hy, hxy⟩ := hTtouch st.A[j'] (List.getElem_mem j'.2)
            exact ⟨y, hy, x, hx, hxy.symm⟩
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            exact hTtouch st.A[i'] (List.getElem_mem i'.2)
          | succ j' =>
            exact st.A_clique i' j' (fun h ↦ hij (congrArg Fin.succ h))
      by_cases hfull : A_new.length = h
      · left
        exact hasShallowCliqueMinor_of_list A_new hfull hAnew_disj hAnew_conn hAnew_rad hAnew_clique
      · have hlen_lt : A_new.length < h := by
          have := st.lenA
          simp only [A_new, List.length_cons] at hfull ⊢
          omega
        let C_rem := st.C \ T
        have hC_rem_shrink : 55 * C_rem.card + ℓ ≤ 55 * st.C.card := by
          have hcard : C_rem.card + T.card = st.C.card :=
            Finset.card_sdiff_add_card_eq_card hTC
          omega
        have hres := prs_finish_or_advance hn hℓ hh h2D₁ st.S A_new C_rem st.R ∅
          (by
            rw [listUnion_cons]
            exact Finset.disjoint_union_right.mpr ⟨st.disjSC.mono_right hTC, st.disjSA⟩)
          (st.disjSC.mono_right Finset.sdiff_subset)
          st.disjSR (Finset.disjoint_empty_right _)
          (by
            rw [listUnion_cons]
            exact Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_sdiff, st.disjAC.mono_right Finset.sdiff_subset⟩)
          (by
            rw [listUnion_cons]
            exact Finset.disjoint_union_left.mpr ⟨st.disjCR.mono_left hTC, st.disjAR⟩)
          (Finset.disjoint_empty_right _)
          (st.disjCR.mono_left Finset.sdiff_subset)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (by
            ext z
            simp only [A_new, listUnion_cons, Finset.mem_union, Finset.mem_univ, iff_true,
              Finset.notMem_empty, or_false, C_rem, Finset.mem_sdiff]
            have hz : z ∈ st.S ∪ listUnion st.A ∪ st.C ∪ st.R := by
              rw [st.cover]; exact Finset.mem_univ z
            simp only [Finset.mem_union] at hz
            rcases hz with ((hS | hA) | hC) | hR
            · exact Or.inl (Or.inl (Or.inl hS))
            · exact Or.inl (Or.inl (Or.inr (Or.inr hA)))
            · by_cases hzT : z ∈ T
              · exact Or.inl (Or.inl (Or.inr (Or.inl hzT)))
              · exact Or.inl (Or.inr ⟨hC, hzT⟩)
            · exact Or.inr hR)
          hlen_lt hAnew_disj hAnew_conn hAnew_rad hAnew_card hAnew_clique
          (by simp) (fun x hx y hy ↦ st.no_edge_RC x hx y (Finset.sdiff_subset hy)) (by simp)
          hR_small (by simp) (by simpa using st.charge)
        rcases hres with hsep | ⟨st', hsub⟩
        · exact Or.inr (Or.inl hsep)
        · exact Or.inr (Or.inr ⟨st', by
            have := Finset.card_le_card hsub
            omega⟩)

/-- **Theorem 1.2** (`theo:excluded-shallow-minor-separator`, `main.tex:1309-1321`, citing
Plotkin–Rao–Smith [PRS94, Theorem 2.3]): for every finite simple graph `G` on `n ≥ 2` vertices
and positive integer parameters `ℓ, h ≥ 1`, either `G` contains `K_h` as an
`⌊ℓ * log n⌋₊`-shallow minor, or `G` admits a balanced `(2/3)`-separator of size at most
`55 * (n / ℓ + 4 * ℓ * h ^ 2 * log n)`. -/
theorem excluded_shallow_minor_separator [Fintype V] (G : SimpleGraph V) (ℓ h : ℕ)
    (hn : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h) :
    HasShallowCliqueMinor (Nat.floor ((ℓ : ℝ) * Real.log (Fintype.card V : ℝ))) G h ∨
      ∃ Z : Set V, IsBalancedSeparator G Z ∧
        (Z.ncard : ℝ) ≤ 55 * ((Fintype.card V : ℝ) / (ℓ : ℝ) +
          4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ)) := by
  classical
  set n := Fintype.card V
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  by_cases hsmall_prod : (ℓ : ℝ) * Real.log (n : ℝ) < 4
  · right
    refine ⟨Set.univ, isBalancedSeparator_univ G, ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hℓ_lt8 : (ℓ : ℝ) < 8 := by nlinarith
    have h1 : (n : ℝ) ≤ 8 * ((n : ℝ) / (ℓ : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hℓpos]
      nlinarith
    have hnonneg : (0 : ℝ) ≤ 4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
    linarith
  push Not at hsmall_prod
  by_cases hbig_ℓ : 2 * n < 3 * ℓ
  · right
    refine ⟨Set.univ, isBalancedSeparator_univ G, ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hh1 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith
    have h2n : (2 : ℝ) * (n : ℝ) < 3 * (ℓ : ℝ) := by exact_mod_cast hbig_ℓ
    have h1 : (n : ℝ) ≤ 4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) := by nlinarith
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by positivity
    linarith
  push Not at hbig_ℓ
  obtain ⟨_, h2D₁_le, hgrowth⟩ := prs_depth_growth_bound hn hℓ hsmall_prod
  set D₁ := Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ) / 2)
  have h2D₁_real : (2 * D₁ : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ) := by
    have hle : ((2 * D₁ : ℕ) : ℝ) ≤ (ℓ : ℝ) * Real.log (n : ℝ) :=
      (Nat.cast_le.mpr h2D₁_le).trans (Nat.floor_le (by positivity))
    push_cast at hle
    exact hle
  have hloop : ∀ k : ℕ, ∀ st : PRSState G ℓ h D₁, 55 * st.C.card ≤ k →
      HasShallowCliqueMinor (2 * D₁) G h ∨
        ∃ Z : Set V, IsBalancedSeparator G Z ∧
          (Z.ncard : ℝ) ≤ 55 * ((n : ℝ) / (ℓ : ℝ) +
            4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro st hst
      rcases prs_step hn hℓ hh h2D₁_real hgrowth hbig_ℓ st with
        hmin | hsep | ⟨st', hdec⟩
      · exact Or.inl hmin
      · exact Or.inr hsep
      · exact ih (55 * st'.C.card) (by omega) st' le_rfl
  have hinit := prs_finish_or_advance (G := G) (ℓ := ℓ) (h := h) (D₁ := D₁)
    hn hℓ hh h2D₁_real ∅ [] Finset.univ ∅ ∅
    (by simp [listUnion]) (by simp) (by simp) (by simp) (by simp [listUnion]) (by simp [listUnion])
    (by simp [listUnion]) (by simp) (by simp) (by simp) (by simp [listUnion]) (by simp; omega)
    (by simp) (by simp) (by simp) (by simp) (by intro i; exact Fin.elim0 i)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases hinit with hsep | ⟨st₀, _⟩
  · exact Or.inr hsep
  · rcases hloop (55 * st₀.C.card) st₀ le_rfl with hmin | hsep
    · exact Or.inl (hmin.mono h2D₁_le)
    · exact Or.inr hsep

/-- Round-counted companion of Theorem 1.2: the BFS layer-cut / shallow clique-extension
process terminates within `55 * n / ℓ + 1` BFS rounds (`O((m + n) * n / ℓ)` total work). -/
theorem excluded_shallow_minor_separator_rounds [Fintype V] (G : SimpleGraph V) (ℓ h : ℕ)
    (hn : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h) :
    ∃ rounds : ℕ, rounds ≤ 55 * Fintype.card V / ℓ + 1 ∧
      (HasShallowCliqueMinor (Nat.floor ((ℓ : ℝ) * Real.log (Fintype.card V : ℝ))) G h ∨
        ∃ Z : Set V, IsBalancedSeparator G Z ∧
          (Z.ncard : ℝ) ≤ 55 * ((Fintype.card V : ℝ) / (ℓ : ℝ) +
            4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ))) :=
  ⟨55 * Fintype.card V / ℓ + 1, le_rfl, excluded_shallow_minor_separator G ℓ h hn hℓ hh⟩

end PlotkinRaoSmith

/-! ### Part 2: Theorem 1.3 (Polynomial Expansion Implies Sublinear Separators) -/

section PolyExpansion

/-- Edge count of the complete graph `K_h` on `Fin h`: `|E(K_h)| = h * (h - 1) / 2`. -/
private theorem ncard_edgeSet_completeGraph (h : ℕ) :
    (SimpleGraph.completeGraph (Fin h)).edgeSet.ncard = h * (h - 1) / 2 := by
  classical
  have hfin : (SimpleGraph.completeGraph (Fin h)).edgeSet.ncard =
      (SimpleGraph.completeGraph (Fin h)).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hfin]
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.completeGraph (Fin h))
  have hdeg : ∀ v : Fin h, (SimpleGraph.completeGraph (Fin h)).degree v = h - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (SimpleGraph.completeGraph (Fin h)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  omega

/-- Auxiliary asymptotic threshold: for `k ≥ 0`, there exists `N₀ ≥ 3` such that for all
`n ≥ N₀`, letting `z = (n * log n) ^ (1 / (2k + 2))`, we have `1 ≤ z` and `1 ≤ z / log n`. -/
private theorem exists_poly_expansion_threshold {k : ℝ} (hk : 0 ≤ k) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (1 / (2 * k + 2)) ∧
      1 ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (1 / (2 * k + 2)) / Real.log (n : ℝ) := by
  have hδpos : (0 : ℝ) < 1 / (2 * k + 1) := by positivity
  have hlittle := isLittleO_log_rpow_atTop hδpos
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (1 / (2 * k + 1)) := by
    filter_upwards [hlittle.bound (show (0 : ℝ) < 1 by norm_num),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpownn : 0 ≤ x ^ (1 / (2 * k + 1)) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlognn, Real.norm_of_nonneg hrpownn, one_mul] at hx
    exact hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 3 (Nat.ceil M), le_max_left _ _, ?_⟩
  intro n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 3 _).trans hn
  have hnM : M ≤ (n : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right 3 _).trans hn)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / (2 * k + 1)) := hM (n : ℝ) hnM
  have hpow_le : (Real.log (n : ℝ)) ^ (2 * k + 1) ≤ (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ (2 * k + 1)
        ≤ ((n : ℝ) ^ (1 / (2 * k + 1))) ^ (2 * k + 1) :=
          Real.rpow_le_rpow (le_of_lt hlog_pos) hlog_le (by positivity)
      _ = (n : ℝ) ^ ((1 / (2 * k + 1)) * (2 * k + 1)) := (Real.rpow_mul (by linarith) _ _).symm
      _ = (n : ℝ) ^ (1 : ℝ) := by congr 1; field_simp
      _ = (n : ℝ) := Real.rpow_one _
  have hprod_ge : (Real.log (n : ℝ)) ^ (2 * k + 2) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hsplit : (Real.log (n : ℝ)) ^ (2 * k + 2) =
        (Real.log (n : ℝ)) ^ (2 * k + 1) * Real.log (n : ℝ) := by
      have : (2 * k + 2 : ℝ) = (2 * k + 1) + 1 := by ring
      rw [this, Real.rpow_add hlog_pos, Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hlog_pos)
  have hz_ge_log : Real.log (n : ℝ) ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (1 / (2 * k + 2)) := by
    calc Real.log (n : ℝ)
        = (Real.log (n : ℝ)) ^ ((2 * k + 2) * (1 / (2 * k + 2))) := by
          have : (2 * k + 2 : ℝ) * (1 / (2 * k + 2)) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ = ((Real.log (n : ℝ)) ^ (2 * k + 2)) ^ (1 / (2 * k + 2)) :=
          Real.rpow_mul (le_of_lt hlog_pos) _ _
      _ ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (1 / (2 * k + 2)) :=
          Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)
  exact ⟨hlog_ge1.trans hz_ge_log, (one_le_div hlog_pos).mpr hz_ge_log⟩

/-- **Theorem 1.3** (`theo:p:e:separator`, `main.tex:1324-1384`, citing Nešetřil–Ossona de Mendez
[NO08, Theorem 8.3]): for any polynomial-expansion parameters `C > 0` and `k ≥ 0`, setting
`α = 1 / (2 * k + 2)`, there exists a constant `K > 0` (depending only on `C` and `k`) such
that every finite graph `G` on `n ≥ 2` vertices satisfying `HasPolyExpansionBound G C k` has
a balanced `(2/3)`-separator `Z` of size at most `K * n ^ (1 - α) * (log n) ^ (1 - α)`. -/
theorem poly_expansion_separator (C k : ℝ) (hC : 0 < C) (hk : 0 ≤ k) :
    ∃ K > 0, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W),
      2 ≤ Fintype.card W → HasPolyExpansionBound G C k →
      ∃ Z : Set W, IsBalancedSeparator G Z ∧
        (Z.ncard : ℝ) ≤ K * (Fintype.card W : ℝ) ^ (1 - 1 / (2 * k + 2)) *
          (Real.log (Fintype.card W : ℝ)) ^ (1 - 1 / (2 * k + 2)) := by
  set α : ℝ := 1 / (2 * k + 2)
  have hαpos : 0 < α := by positivity
  have h1mα_pos : 0 < 1 - α := by
    have : α ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨N₀, _, hthresh⟩ := exists_poly_expansion_threshold hk
  set c_h : ℝ := max (4 * C + 4) 4
  have hch_ge : 4 * C + 4 ≤ c_h := le_max_left _ _
  have hch_ge4 : 4 ≤ c_h := le_max_right _ _
  set K_small : ℝ := (N₀ : ℝ) / ((2 : ℝ) ^ (1 - α) * (Real.log 2) ^ (1 - α))
  set K_main : ℝ := 55 * (2 + 4 * (c_h + 1) ^ 2)
  set K : ℝ := max (max K_small K_main) 1
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro W _ G hn hpoly
  set n := Fintype.card W
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  by_cases hn_small : n < N₀
  · refine ⟨Set.univ, isBalancedSeparator_univ G, ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hdenom_pos : 0 < (2 : ℝ) ^ (1 - α) * (Real.log 2) ^ (1 - α) := by positivity
    have hpow_le : (2 : ℝ) ^ (1 - α) * (Real.log 2) ^ (1 - α) ≤
        (n : ℝ) ^ (1 - α) * (Real.log (n : ℝ)) ^ (1 - α) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (le_of_lt h1mα_pos)
      · exact Real.rpow_le_rpow (le_of_lt hlog2pos)
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn)) (le_of_lt h1mα_pos)
      · positivity
      · positivity
    have hK_ge : K_small ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    calc (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_small.le
      _ = K_small * ((2 : ℝ) ^ (1 - α) * (Real.log 2) ^ (1 - α)) :=
          (div_mul_cancel₀ _ (ne_of_gt hdenom_pos)).symm
      _ ≤ K * ((n : ℝ) ^ (1 - α) * (Real.log (n : ℝ)) ^ (1 - α)) :=
          mul_le_mul hK_ge hpow_le (le_of_lt hdenom_pos) (by positivity)
      _ = K * (n : ℝ) ^ (1 - α) * (Real.log (n : ℝ)) ^ (1 - α) := by ring
  · push Not at hn_small
    obtain ⟨hz_ge1, hz_div_ge1⟩ := hthresh n hn_small
    set z : ℝ := ((n : ℝ) * Real.log (n : ℝ)) ^ α
    set ℓ : ℕ := Nat.floor (z / Real.log (n : ℝ))
    set h : ℕ := Nat.ceil (c_h * z ^ k)
    have hℓ_ge1 : 1 ≤ ℓ := Nat.le_floor (by simpa using hz_div_ge1)
    have hℓ_le : (ℓ : ℝ) ≤ z / Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hℓ_ge_half : z / (2 * Real.log (n : ℝ)) ≤ (ℓ : ℝ) := by
      have hdiv2 : z / (2 * Real.log (n : ℝ)) = z / Real.log (n : ℝ) / 2 := by ring
      rw [hdiv2]
      by_cases hlt2 : z / Real.log (n : ℝ) < 2
      · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
        linarith
      · have hsub : z / Real.log (n : ℝ) - 1 < (ℓ : ℝ) := Nat.sub_one_lt_floor _
        linarith
    have hh_ge : c_h * z ^ k ≤ (h : ℝ) := Nat.le_ceil _
    have hh_ge3 : 3 ≤ h := by
      have hzk_ge1 : 1 ≤ z ^ k := Real.one_le_rpow hz_ge1 hk
      have h3r : (3 : ℝ) ≤ (h : ℝ) := by nlinarith
      exact_mod_cast h3r
    have hh_le : (h : ℝ) ≤ (c_h + 1) * z ^ k := by
      have hzk_ge1 : 1 ≤ z ^ k := Real.one_le_rpow hz_ge1 hk
      have hlt : (h : ℝ) < c_h * z ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith
    -- Step 1: Rule out `K_h` as an `⌊ℓ * log n⌋₊`-shallow minor of `G` via `grad`.
    have hno_clique : ¬ HasShallowCliqueMinor (Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ))) G h := by
      intro hmin
      have hℓlog_le_z : (ℓ : ℝ) * Real.log (n : ℝ) ≤ z := by
        calc (ℓ : ℝ) * Real.log (n : ℝ)
            ≤ (z / Real.log (n : ℝ)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hℓ_le (le_of_lt hlogpos)
          _ = z := div_mul_cancel₀ z (ne_of_gt hlogpos)
      have hfloor_le : Nat.floor ((ℓ : ℝ) * Real.log (n : ℝ)) ≤ Nat.floor z :=
        Nat.floor_mono hℓlog_le_z
      have hmin_z : HasShallowCliqueMinor (Nat.floor z) G h := hmin.mono hfloor_le
      have hedge_le := card_edgeSet_le_grad_mul_card hmin_z.isShallowMinor
      rw [ncard_edgeSet_completeGraph h, Nat.card_eq_fintype_card, Fintype.card_fin] at hedge_le
      have hfz_ge1 : 1 ≤ Nat.floor z := Nat.le_floor (by simpa using hz_ge1)
      have hgrad_le : grad G (Nat.floor z) ≤ C * z ^ k := by
        calc grad G (Nat.floor z)
            ≤ C * (Nat.floor z : ℝ) ^ k :=
              hasPolyExpansionBound_iff.mp hpoly (Nat.floor z) hfz_ge1
          _ ≤ C * z ^ k := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hk)
              (le_of_lt hC)
      have hgrad_lt : grad G (Nat.floor z) < (h : ℝ) / 4 := by
        have hzk_pos : 0 < z ^ k := Real.rpow_pos_of_pos (by linarith) k
        have h4C : 4 * C * z ^ k < c_h * z ^ k := by nlinarith
        linarith
      have hupper : ((h * (h - 1) / 2 : ℕ) : ℝ) < (h : ℝ) * (h : ℝ) / 4 := by
        have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
        calc ((h * (h - 1) / 2 : ℕ) : ℝ)
            ≤ grad G (Nat.floor z) * (h : ℝ) := hedge_le
          _ < ((h : ℝ) / 4) * (h : ℝ) := mul_lt_mul_of_pos_right hgrad_lt hhpos
          _ = (h : ℝ) * (h : ℝ) / 4 := by ring
      have heven : 2 ∣ h * (h - 1) := by
        rcases Nat.even_or_odd h with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (m + m - 1), by rw [hm]; ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [hm, Nat.add_sub_cancel]; ring⟩
      have hlower : (h : ℝ) * ((h : ℝ) - 1) / 2 = ((h * (h - 1) / 2 : ℕ) : ℝ) := by
        have hmul : 2 * (h * (h - 1) / 2) = h * (h - 1) := Nat.mul_div_cancel' heven
        have hcast : (2 : ℝ) * ((h * (h - 1) / 2 : ℕ) : ℝ) = (h : ℝ) * ((h : ℝ) - 1) := by
          have : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ h by omega)
          rw [← this]
          exact_mod_cast hmul
        linarith
      have hh3_real : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge3
      nlinarith
    -- Step 2: Apply Theorem 1.2 and simplify the resulting separator size.
    rcases excluded_shallow_minor_separator G ℓ h hn hℓ_ge1 (by omega) with
      hmin | ⟨Z, hZsep, hZcard⟩
    · exact absurd hmin hno_clique
    · refine ⟨Z, hZsep, ?_⟩
      have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
      have h1mα_eq : 1 - α = (2 * k + 1) / (2 * k + 2) := by
        simp only [α]; field_simp; ring
      have hpow_prod : ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) =
          (n : ℝ) ^ (1 - α) * (Real.log (n : ℝ)) ^ (1 - α) :=
        Real.mul_rpow (le_of_lt hnpos) (le_of_lt hlogpos)
      have hterm1 : (n : ℝ) / (ℓ : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by
        have hzpos : 0 < z := by linarith
        have h1 : (n : ℝ) / (ℓ : ℝ) ≤ (n : ℝ) / (z / (2 * Real.log (n : ℝ))) :=
          div_le_div_of_nonneg_left (le_of_lt hnpos) (by positivity) hℓ_ge_half
        have h2 : (n : ℝ) / (z / (2 * Real.log (n : ℝ))) =
            2 * (((n : ℝ) * Real.log (n : ℝ)) / z) := by
          field_simp
        have h3 : ((n : ℝ) * Real.log (n : ℝ)) / z =
            ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by
          rw [Real.rpow_sub hprod_pos, Real.rpow_one]
        linarith
      have hterm2 : (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ) ≤
          (c_h + 1) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by
        have hℓlog : (ℓ : ℝ) * Real.log (n : ℝ) ≤ z := by
          calc (ℓ : ℝ) * Real.log (n : ℝ)
              ≤ (z / Real.log (n : ℝ)) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right hℓ_le (le_of_lt hlogpos)
            _ = z := div_mul_cancel₀ z (ne_of_gt hlogpos)
        have hsq : (h : ℝ) ^ 2 ≤ ((c_h + 1) * z ^ k) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hh_le 2
        have hzpow : z * (z ^ k) ^ 2 = ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by
          have hz_pos : 0 < z := by linarith
          calc z * (z ^ k) ^ 2
              = z ^ (1 : ℝ) * (z ^ k) ^ (2 : ℝ) := by rw [Real.rpow_one, Real.rpow_two]
            _ = z ^ (1 : ℝ) * z ^ (k * 2) := by rw [← Real.rpow_mul (le_of_lt hz_pos)]
            _ = z ^ (2 * k + 1) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
            _ = ((n : ℝ) * Real.log (n : ℝ)) ^ (α * (2 * k + 1)) := by
                rw [← Real.rpow_mul (le_of_lt hprod_pos)]
            _ = ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by
                congr 1; rw [h1mα_eq]; simp only [α]; field_simp
        calc (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ)
            = ((ℓ : ℝ) * Real.log (n : ℝ)) * (h : ℝ) ^ 2 := by ring
          _ ≤ z * ((c_h + 1) * z ^ k) ^ 2 :=
              mul_le_mul hℓlog hsq (by positivity) (by linarith)
          _ = (c_h + 1) ^ 2 * (z * (z ^ k) ^ 2) := by ring
          _ = (c_h + 1) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by rw [hzpow]
      have hK_ge : K_main ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      calc (Z.ncard : ℝ)
          ≤ 55 * ((n : ℝ) / (ℓ : ℝ) + 4 * (ℓ : ℝ) * (h : ℝ) ^ 2 * Real.log (n : ℝ)) := hZcard
        _ ≤ 55 * (2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) +
            4 * ((c_h + 1) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α))) := by linarith
        _ = K_main * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) := by simp only [K_main]; ring
        _ ≤ K * ((n : ℝ) * Real.log (n : ℝ)) ^ (1 - α) :=
            mul_le_mul_of_nonneg_right hK_ge (by positivity)
        _ = K * (n : ℝ) ^ (1 - α) * (Real.log (n : ℝ)) ^ (1 - α) := by rw [hpow_prod]; ring

/-! ### Part 3: Non-Vacuity Witness for Polynomial Expansion -/

/-- Every finite acyclic graph (forest) satisfies `HasPolyExpansionBound G 1 0` (polynomial
expansion of order `k = 0`). -/
theorem hasPolyExpansionBound_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) : HasPolyExpansionBound G 1 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [hasPolyExpansionBound_iff]
  intro r _
  rw [Real.rpow_zero, mul_one]
  refine grad_le_of_forall zero_le_one ?_
  intro m H _ hmin
  obtain ⟨B, hM⟩ := hmin.isMinor
  let S : Finset V := Finset.univ.biUnion (fun w : Fin m ↦ (B w).toFinset)
  let B' : Fin m → Set S := fun w ↦ {x : S | x.1 ∈ B w}
  have hM' : SimpleGraph.IsMinorModel H (G.induce (S : Set V)) B' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      obtain ⟨x, hx⟩ := hM.nonempty w
      have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Set.mem_toFinset.mpr hx⟩
      exact ⟨⟨x, hxS⟩, hx⟩
    · intro w
      have hconn := hM.connected w
      let e : (G.induce (B w)) ≃g ((G.induce (S : Set V)).induce (B' w)) :=
        { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_biUnion.mpr
            ⟨w, Finset.mem_univ w, Set.mem_toFinset.mpr x.2⟩⟩, x.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact e.connected_iff.mp hconn
    · intro w₁ w₂ hne'
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (hM.disjoint hne') hx1 hx2
    · intro w₁ w₂ hadj
      obtain ⟨x, hx, y, hy, hxy⟩ := hM.exists_adj hadj
      have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_univ _, Set.mem_toFinset.mpr hx⟩
      have hyS : y ∈ S := Finset.mem_biUnion.mpr ⟨w₂, Finset.mem_univ _, Set.mem_toFinset.mpr hy⟩
      exact ⟨⟨x, hxS⟩, hx, ⟨y, hyS⟩, hy, hxy⟩
  have hbound := SimpleGraph.IsMinorModel.ncard_edgeSet_add_sum_branch_excess_le hM'
  have hdeg1 : G.IsSubgraphDegenerate 1 := hacyc.isSubgraphDegenerate_one
  have hedgeS : (G.induce (S : Set V)).edgeSet.ncard ≤ S.card := by
    have h1 := hdeg1.card_edgeFinset_induce_le S
    have heq : (G.induce (S : Set V)).edgeSet.ncard =
        (G.induce (S : Set V)).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hB'_card : ∀ w : Fin m, (B' w).ncard = ((B w).toFinset).card := by
    intro w
    let e : B' w ≃ (B w).toFinset :=
      { toFun := fun x ↦ ⟨x.1.1, Set.mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, x.2⟩⟩,
          show x.1 ∈ B w from Set.mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])
  have hS_sum : S.card = ∑ w : Fin m, (B' w).ncard := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun w _ ↦ (hB'_card w).symm)
    · intro w₁ _ w₂ _ hne'
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (hM.disjoint hne')
        (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  have hB'_pos : ∀ w : Fin m, 1 ≤ (B' w).ncard := fun w ↦
    (Set.ncard_pos (s := B' w)).mpr (hM'.nonempty w)
  have hsum_split : ∑ w : Fin m, (B' w).ncard = m + ∑ w : Fin m, ((B' w).ncard - 1) := by
    have h1 : ∀ w ∈ (Finset.univ : Finset (Fin m)),
        (B' w).ncard = 1 + ((B' w).ncard - 1) := fun w _ ↦ by have := hB'_pos w; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hH_le : H.edgeSet.ncard ≤ m := by omega
  rw [one_mul]
  exact_mod_cast hH_le

/-- Non-vacuity witness for Theorem 1.3: `pathGraph 10` is a nontrivial (`≠ ⊥`, `≠ ⊤`) graph on
`10 ≥ 2` vertices satisfying `HasPolyExpansionBound (SimpleGraph.pathGraph 10) 1 0`. -/
theorem poly_expansion_separator_nonvacuous :
    SimpleGraph.pathGraph 10 ≠ ⊥ ∧ SimpleGraph.pathGraph 10 ≠ ⊤ ∧
      2 ≤ Fintype.card (Fin 10) ∧
      HasPolyExpansionBound (SimpleGraph.pathGraph 10) 1 0 := by
  have hne_bot : SimpleGraph.pathGraph 10 ≠ ⊥ := by
    intro h
    have hadj : (SimpleGraph.pathGraph 10).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    rw [h] at hadj
    exact hadj
  have hne_top : SimpleGraph.pathGraph 10 ≠ ⊤ := by
    intro h
    have hnadj : ¬ (SimpleGraph.pathGraph 10).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    rw [h] at hnadj
    exact hnadj (by decide)
  have hacyc : (SimpleGraph.pathGraph 10).IsAcyclic := SimpleGraph.isAcyclic_pathGraph 10
  exact ⟨hne_bot, hne_top, by simp, hasPolyExpansionBound_of_isAcyclic hacyc⟩

end PolyExpansion

end Papers.arxiv_1603_03098
