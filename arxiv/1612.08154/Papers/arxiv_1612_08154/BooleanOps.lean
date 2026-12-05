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

public import Cslib.Computability.Automata.DA.Prod
public import Papers.arxiv_1612_08154.Defs
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.WLOG

/-!
# Boolean Operations, Normalization Shift, Non-Emptiness, and Saturation Witnesses

Mathematical core of Section 4 of `arXiv:1612.08154`:

- **Theorem 1** (`thm:fdfa-complementation`, `main.tex:368-370`): complementation `FDFA.compl`
  preserving size and saturation.
- **Lemma 1** (`lem:normalization`, `main.tex:381-385`): cyclic/power shifts of a normalized
  pair remain self-normalized (`daNormalize_shift_self`).
- **Theorem 2** (`thm:fdfa-union-and-intersection`, `main.tex:395-397`): product intersection
  `FDFA.inter` and union `FDFA.union` of saturated FDFAs of sizes `(n₁, k₁)` and `(n₂, k₂)`,
  producing saturated FDFAs of size `(n₁ * n₂, k₁ * k₂)`.
- **Non-emptiness criterion** (`thm:non-emptiness`, `main.tex:464`): `FDFA.nonempty_iff` and its
  length-bounded form `FDFA.nonempty_iff_bounded`.
- **Unsaturation witness bound** (`thm:SaturationIsInPspace`, `main.tex:488-496`):
  `FDFA.not_isSaturated_iff_cycle` and `FDFA.not_isSaturated_iff_bounded_witness`.

The complexity-theoretic halves (constant space, logspace, `NL`-completeness, `PSPACE`) are
proved on concrete encoded FDFAs in `ComplexityEnc.lean` and `ComplexityDecisions.lean`.
-/

public section

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata

/-! ### Complementation (Theorem 1, `thm:fdfa-complementation`, `main.tex:368-370`) -/

namespace FDFA

variable {Q Q₁ Q₂ Symbol : Type*} {P : Q → Type*} {P₁ : Q₁ → Type*} {P₂ : Q₂ → Type*}

/-- The complement FDFA `F^c` obtained by complementing the accepting state set of every
progress DFA (`main.tex:372`). -/
def compl (F : FDFA Q P Symbol) : FDFA Q P Symbol where
  leading := F.leading
  progress q := { F.progress q with accept := (F.progress q).acceptᶜ }

/-- Theorem 1 (language, `thm:fdfa-complementation`, `main.tex:369`):
`⟦F^c⟧ = Σ*+ \ ⟦F⟧`. -/
theorem language_compl [Finite Q] (F : FDFA Q P Symbol) :
    F.compl.language = F.languageᶜ := by
  ext p
  rw [Set.mem_compl_iff, FDFA.mem_language, FDFA.mem_language, FDFA.accepts_iff, FDFA.accepts_iff]
  rfl

/-- Theorem 1 (size, `thm:fdfa-complementation`, `main.tex:369`): `|F^c| = |F|`. -/
theorem size_compl [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    F.compl.size = F.size := by
  rw [FDFA.size_eq, FDFA.size_eq]

/-- Theorem 1 (saturation, `thm:fdfa-complementation`, `main.tex:369`):
`F^c` is saturated iff `F` is saturated. -/
theorem isSaturated_compl_iff [Finite Q] (F : FDFA Q P Symbol) :
    F.compl.IsSaturated ↔ F.IsSaturated := by
  simp only [FDFA.isSaturated_iff, language_compl, Set.mem_compl_iff, not_iff_not]

end FDFA

/-! ### Normalization Shift Lemma (Lemma 1, `lem:normalization`, `main.tex:381-385`) -/

private theorem append_repeatWord_rotate {Symbol : Type*} (y' y'' : List Symbol) (j : ℕ) :
    y' ++ repeatWord (y'' ++ y') j = repeatWord (y' ++ y'') j ++ y' := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [repeatWord_succ, repeatWord_succ]
    calc y' ++ ((y'' ++ y') ++ repeatWord (y'' ++ y') j)
        = (y' ++ y'') ++ (y' ++ repeatWord (y'' ++ y') j) := by simp [List.append_assoc]
      _ = (y' ++ y'') ++ (repeatWord (y' ++ y'') j ++ y') := by rw [ih]
      _ = ((y' ++ y'') ++ repeatWord (y' ++ y'') j) ++ y' := by simp [List.append_assoc]

/-- Rotating a nonempty concatenation `y' ++ y''` yields a nonempty word `y'' ++ y'`. -/
theorem rotate_ne_nil {Symbol : Type*} {y' y'' : List Symbol} (hy : y' ++ y'' ≠ []) :
    y'' ++ y' ≠ [] := by
  intro h
  apply hy
  have h1 : y'' = [] ∧ y' = [] := List.append_eq_nil_iff.mp h
  simp [h1.1, h1.2]

/-- **Lemma 1 (`lem:normalization`, `main.tex:381-385`)**: if `(x, y)` is the normalization of
some `(u, v) ∈ Σ*+` with respect to `Q`, then for every `i ≥ 0`, `j ≥ 1`, and decomposition
`y = y' y''`, the pair `(x y^i y', (y'' y')^j)` is the normalization of itself w.r.t. `Q`. -/
theorem daNormalize_shift_self {Q Symbol : Type*} [Finite Q] (da : DA Q Symbol)
    (p : UpPair Symbol) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (y' y'' : List Symbol)
    (hy : (daNormalize da p).per = y' ++ y'') :
    let xy := daNormalize da p
    let p₁ : UpPair Symbol :=
      ⟨xy.pre ++ repeatWord xy.per i ++ y',
       repeatWord (y'' ++ y') j,
       repeatWord_ne_nil (rotate_ne_nil (hy ▸ xy.per_ne_nil)) hj⟩
    daNormalize da p₁ = p₁ := by
  intro xy p₁
  rw [daNormalize_eq_self_iff da p₁]
  have hloop : da.mtr (da.mtr da.start xy.pre) xy.per = da.mtr da.start xy.pre :=
    daNormalize_mtr_per da p
  have hrep : ∀ m, da.mtr (da.mtr da.start xy.pre) (repeatWord xy.per m) =
      da.mtr da.start xy.pre := by
    intro m
    induction m with
    | zero => simp [FLTS.mtr_nil_eq]
    | succ m ih => rw [repeatWord_succ, FLTS.mtr_append_eq, hloop, ih]
  have h1 : da.mtr da.start p₁.pre = da.mtr (da.mtr da.start xy.pre) y' := by
    simp only [p₁, FLTS.mtr_append_eq, hrep i]
  have h2 : da.mtr da.start (p₁.pre ++ p₁.per) = da.mtr (da.mtr da.start xy.pre) y' := by
    have hconcat : p₁.pre ++ p₁.per =
        xy.pre ++ repeatWord xy.per (i + j) ++ y' := by
      simp only [p₁, List.append_assoc]
      congr 1
      rw [repeatWord_add, List.append_assoc]
      congr 1
      rw [append_repeatWord_rotate, ← hy]
    rw [hconcat, FLTS.mtr_append_eq, FLTS.mtr_append_eq, hrep (i + j)]
  rw [h1, h2]

/-! ### Union and Intersection of Saturated FDFAs (Theorem 2, `main.tex:395-397`) -/

/-- Intersection product `D₁ ⊗ D₂` of two DFAs (`main.tex:408`). -/
def finAccInter {Q₁ Q₂ Symbol : Type*} (D₁ : DA.FinAcc Q₁ Symbol) (D₂ : DA.FinAcc Q₂ Symbol) :
    DA.FinAcc (Q₁ × Q₂) Symbol where
  toDA := D₁.toDA.prod D₂.toDA
  accept := {s | s.1 ∈ D₁.accept ∧ s.2 ∈ D₂.accept}

/-- Union product `D₁ ⊕ D₂` of two DFAs (`main.tex:409`). -/
def finAccUnion {Q₁ Q₂ Symbol : Type*} (D₁ : DA.FinAcc Q₁ Symbol) (D₂ : DA.FinAcc Q₂ Symbol) :
    DA.FinAcc (Q₁ × Q₂) Symbol where
  toDA := D₁.toDA.prod D₂.toDA
  accept := {s | s.1 ∈ D₁.accept ∨ s.2 ∈ D₂.accept}

theorem accepts_finAccInter {Q₁ Q₂ Symbol : Type*}
    (D₁ : DA.FinAcc Q₁ Symbol) (D₂ : DA.FinAcc Q₂ Symbol) (w : List Symbol) :
    Acceptor.Accepts (finAccInter D₁ D₂) w ↔ Acceptor.Accepts D₁ w ∧ Acceptor.Accepts D₂ w := by
  change (D₁.toDA.prod D₂.toDA).mtr (D₁.start, D₂.start) w ∈ _ ↔ _
  rw [DA.prod_mtr_eq]
  rfl

theorem accepts_finAccUnion {Q₁ Q₂ Symbol : Type*}
    (D₁ : DA.FinAcc Q₁ Symbol) (D₂ : DA.FinAcc Q₂ Symbol) (w : List Symbol) :
    Acceptor.Accepts (finAccUnion D₁ D₂) w ↔ Acceptor.Accepts D₁ w ∨ Acceptor.Accepts D₂ w := by
  change (D₁.toDA.prod D₂.toDA).mtr (D₁.start, D₂.start) w ∈ _ ↔ _
  rw [DA.prod_mtr_eq]
  rfl

/-- Normalization indices of a product leading automaton `Q₁ × Q₂` are `(max i₁ i₂, lcm j₁ j₂)`
(`main.tex:423-425`). -/
theorem prod_norm_indices {Q₁ Q₂ Symbol : Type*} [Finite Q₁] [Finite Q₂]
    (da₁ : DA Q₁ Symbol) (da₂ : DA Q₂ Symbol) (p : UpPair Symbol) :
    normPrefixIdx (da₁.prod da₂) p = max (normPrefixIdx da₁ p) (normPrefixIdx da₂ p) ∧
    normPeriodIdx (da₁.prod da₂) p = Nat.lcm (normPeriodIdx da₁ p) (normPeriodIdx da₂ p) := by
  have hj1 : 1 ≤ normPeriodIdx da₁ p := normPeriodIdx_pos da₁ p
  have hj2 : 1 ≤ normPeriodIdx da₂ p := normPeriodIdx_pos da₂ p
  have hlcm_pos : 1 ≤ Nat.lcm (normPeriodIdx da₁ p) (normPeriodIdx da₂ p) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  refine norm_indices_eq_of_iff (da₁.prod da₂) p hlcm_pos fun a b hb => ?_
  have hstep (k : ℕ) :
      daStepIter (da₁.prod da₂) p k = (daStepIter da₁ p k, daStepIter da₂ p k) := by
    rw [daStepIter_eq, daStepIter_eq, daStepIter_eq]
    exact DA.prod_mtr_eq da₁ da₂ (da₁.start, da₂.start) _
  rw [hstep a, hstep (a + b), Prod.mk.injEq, daStepIter_eq_iff_norm da₁ p hb,
    daStepIter_eq_iff_norm da₂ p hb, max_le_iff, Nat.lcm_dvd_iff]
  tauto

namespace FDFA

variable {Q₁ Q₂ Symbol : Type*} {P₁ : Q₁ → Type*} {P₂ : Q₂ → Type*}

/-- Intersection product `H = (Q₁ × Q₂, P₁ ⊗ P₂)` of two FDFAs (`main.tex:416`). -/
def inter (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol) :
    FDFA (Q₁ × Q₂) (fun q => P₁ q.1 × P₂ q.2) Symbol where
  leading := F₁.leading.prod F₂.leading
  progress q := finAccInter (F₁.progress q.1) (F₂.progress q.2)

/-- Union product `H' = (Q₁ × Q₂, P₁ ⊕ P₂)` of two FDFAs (`main.tex:416`). -/
def union (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol) :
    FDFA (Q₁ × Q₂) (fun q => P₁ q.1 × P₂ q.2) Symbol where
  leading := F₁.leading.prod F₂.leading
  progress q := finAccUnion (F₁.progress q.1) (F₂.progress q.2)

private theorem sup_prod_card [Fintype Q₁] [Fintype Q₂]
    [∀ q, Fintype (P₁ q)] [∀ q, Fintype (P₂ q)] (q₁₀ : Q₁) (q₂₀ : Q₂) :
    Finset.univ.sup (fun q : Q₁ × Q₂ => Fintype.card (P₁ q.1 × P₂ q.2)) =
      (Finset.univ.sup fun q₁ : Q₁ => Fintype.card (P₁ q₁)) *
      (Finset.univ.sup fun q₂ : Q₂ => Fintype.card (P₂ q₂)) := by
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul
      (Finset.le_sup (f := fun q₁ : Q₁ => Fintype.card (P₁ q₁)) (Finset.mem_univ q.1))
      (Finset.le_sup (f := fun q₂ : Q₂ => Fintype.card (P₂ q₂)) (Finset.mem_univ q.2))
  · have hne1 : (Finset.univ : Finset Q₁).Nonempty := ⟨q₁₀, Finset.mem_univ _⟩
    have hne2 : (Finset.univ : Finset Q₂).Nonempty := ⟨q₂₀, Finset.mem_univ _⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ hne1 (fun q₁ : Q₁ => Fintype.card (P₁ q₁))
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup _ hne2 (fun q₂ : Q₂ => Fintype.card (P₂ q₂))
    rw [ha, hb, ← Fintype.card_prod]
    exact Finset.le_sup (f := fun q : Q₁ × Q₂ => Fintype.card (P₁ q.1 × P₂ q.2))
      (Finset.mem_univ (a, b))

/-- Theorem 2 (size of intersection, `thm:fdfa-union-and-intersection`, `main.tex:396`):
`|F₁ ∩ F₂| = (n₁ n₂, k₁ k₂)`. -/
theorem size_inter [Fintype Q₁] [Fintype Q₂] [∀ q, Fintype (P₁ q)] [∀ q, Fintype (P₂ q)]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol) :
    (F₁.inter F₂).size = (F₁.size.1 * F₂.size.1, F₁.size.2 * F₂.size.2) := by
  rw [FDFA.size_eq, FDFA.size_fst, FDFA.size_fst, FDFA.size_snd, FDFA.size_snd, Fintype.card_prod]
  exact Prod.ext rfl (sup_prod_card F₁.leading.start F₂.leading.start)

/-- Theorem 2 (size of union, `thm:fdfa-union-and-intersection`, `main.tex:396`):
`|F₁ ∪ F₂| = (n₁ n₂, k₁ k₂)`. -/
theorem size_union [Fintype Q₁] [Fintype Q₂] [∀ q, Fintype (P₁ q)] [∀ q, Fintype (P₂ q)]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol) :
    (F₁.union F₂).size = (F₁.size.1 * F₂.size.1, F₁.size.2 * F₂.size.2) := by
  rw [FDFA.size_eq, FDFA.size_fst, FDFA.size_fst, FDFA.size_snd, FDFA.size_snd, Fintype.card_prod]
  exact Prod.ext rfl (sup_prod_card F₁.leading.start F₂.leading.start)

/-- Core correctness step of Theorem 2 (`main.tex:428-430`): on the product normalization
`xy = daNormalize (Q₁ × Q₂) p`, acceptance by `F₁`'s progress DFA at `Q₁(x)` agrees with
`p ∈ ⟦F₁⟧`. -/
private theorem prod_normalize_accepts_left [Finite Q₁] [Finite Q₂]
    (F₁ : FDFA Q₁ P₁ Symbol) (h₁ : F₁.IsSaturated) (da₂ : DA Q₂ Symbol) (p : UpPair Symbol) :
    let xy := daNormalize (F₁.leading.prod da₂) p
    Acceptor.Accepts (F₁.progress (F₁.leading.mtr F₁.leading.start xy.pre)) xy.per ↔
      p ∈ F₁.language := by
  intro xy
  have hloop_prod := daNormalize_loop (F₁.leading.prod da₂) p
  rw [DA.prod_mtr_eq, DA.prod_mtr_eq, Prod.mk.injEq] at hloop_prod
  have hloop₁ : F₁.leading.mtr F₁.leading.start xy.pre =
      F₁.leading.mtr F₁.leading.start (xy.pre ++ xy.per) := hloop_prod.1
  have hacc_xy : xy ∈ F₁.language ↔
      Acceptor.Accepts (F₁.progress (F₁.leading.mtr F₁.leading.start xy.pre)) xy.per :=
    (FDFA.mem_language F₁ xy).trans (F₁.accepts_of_loop xy hloop₁)
  have hsat_xy : xy ∈ F₁.language ↔ p ∈ F₁.language :=
    h₁.mem_iff (daNormalize_toOmegaSequence (F₁.leading.prod da₂) p)
  exact hacc_xy.symm.trans hsat_xy

private theorem prod_normalize_accepts_right [Finite Q₁] [Finite Q₂]
    (da₁ : DA Q₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol) (h₂ : F₂.IsSaturated) (p : UpPair Symbol) :
    let xy := daNormalize (da₁.prod F₂.leading) p
    Acceptor.Accepts (F₂.progress (F₂.leading.mtr F₂.leading.start xy.pre)) xy.per ↔
      p ∈ F₂.language := by
  intro xy
  have hloop_prod := daNormalize_loop (da₁.prod F₂.leading) p
  rw [DA.prod_mtr_eq, DA.prod_mtr_eq, Prod.mk.injEq] at hloop_prod
  have hloop₂ : F₂.leading.mtr F₂.leading.start xy.pre =
      F₂.leading.mtr F₂.leading.start (xy.pre ++ xy.per) := hloop_prod.2
  have hacc_xy : xy ∈ F₂.language ↔
      Acceptor.Accepts (F₂.progress (F₂.leading.mtr F₂.leading.start xy.pre)) xy.per :=
    (FDFA.mem_language F₂ xy).trans (F₂.accepts_of_loop xy hloop₂)
  have hsat_xy : xy ∈ F₂.language ↔ p ∈ F₂.language :=
    h₂.mem_iff (daNormalize_toOmegaSequence (da₁.prod F₂.leading) p)
  exact hacc_xy.symm.trans hsat_xy

/-- **Theorem 2 (intersection, `thm:fdfa-union-and-intersection`, `main.tex:396`)**:
for saturated FDFAs `F₁, F₂`, `⟦F₁.inter F₂⟧ = ⟦F₁⟧ ∩ ⟦F₂⟧`. -/
theorem language_inter [Finite Q₁] [Finite Q₂]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol)
    (h₁ : F₁.IsSaturated) (h₂ : F₂.IsSaturated) :
    (F₁.inter F₂).language = F₁.language ∩ F₂.language := by
  ext p
  rw [FDFA.mem_language, FDFA.accepts_iff, Set.mem_inter_iff]
  change Acceptor.Accepts (finAccInter
    (F₁.progress ((F₁.leading.prod F₂.leading).mtr (F₁.leading.prod F₂.leading).start
      (daNormalize (F₁.leading.prod F₂.leading) p).pre).1)
    (F₂.progress ((F₁.leading.prod F₂.leading).mtr (F₁.leading.prod F₂.leading).start
      (daNormalize (F₁.leading.prod F₂.leading) p).pre).2))
    (daNormalize (F₁.leading.prod F₂.leading) p).per ↔ _
  rw [DA.prod_mtr_eq, accepts_finAccInter]
  exact and_congr (prod_normalize_accepts_left F₁ h₁ F₂.leading p)
    (prod_normalize_accepts_right F₁.leading F₂ h₂ p)

/-- **Theorem 2 (union, `thm:fdfa-union-and-intersection`, `main.tex:396`)**:
for saturated FDFAs `F₁, F₂`, `⟦F₁.union F₂⟧ = ⟦F₁⟧ ∪ ⟦F₂⟧`. -/
theorem language_union [Finite Q₁] [Finite Q₂]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol)
    (h₁ : F₁.IsSaturated) (h₂ : F₂.IsSaturated) :
    (F₁.union F₂).language = F₁.language ∪ F₂.language := by
  ext p
  rw [FDFA.mem_language, FDFA.accepts_iff, Set.mem_union]
  change Acceptor.Accepts (finAccUnion
    (F₁.progress ((F₁.leading.prod F₂.leading).mtr (F₁.leading.prod F₂.leading).start
      (daNormalize (F₁.leading.prod F₂.leading) p).pre).1)
    (F₂.progress ((F₁.leading.prod F₂.leading).mtr (F₁.leading.prod F₂.leading).start
      (daNormalize (F₁.leading.prod F₂.leading) p).pre).2))
    (daNormalize (F₁.leading.prod F₂.leading) p).per ↔ _
  rw [DA.prod_mtr_eq, accepts_finAccUnion]
  exact or_congr (prod_normalize_accepts_left F₁ h₁ F₂.leading p)
    (prod_normalize_accepts_right F₁.leading F₂ h₂ p)

/-- Saturation of `F₁.inter F₂` when `F₁` and `F₂` are saturated (`main.tex:441`). -/
theorem isSaturated_inter [Finite Q₁] [Finite Q₂]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol)
    (h₁ : F₁.IsSaturated) (h₂ : F₂.IsSaturated) :
    (F₁.inter F₂).IsSaturated := by
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ heq
  rw [language_inter F₁ F₂ h₁ h₂]
  simp only [Set.mem_inter_iff, h₁.mem_iff heq, h₂.mem_iff heq]

/-- Saturation of `F₁.union F₂` when `F₁` and `F₂` are saturated (`main.tex:441`). -/
theorem isSaturated_union [Finite Q₁] [Finite Q₂]
    (F₁ : FDFA Q₁ P₁ Symbol) (F₂ : FDFA Q₂ P₂ Symbol)
    (h₁ : F₁.IsSaturated) (h₂ : F₂.IsSaturated) :
    (F₁.union F₂).IsSaturated := by
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ heq
  rw [language_union F₁ F₂ h₁ h₂]
  simp only [Set.mem_union, h₁.mem_iff heq, h₂.mem_iff heq]

/-! ### Non-Emptiness Criterion (`thm:non-emptiness`, `main.tex:464`) -/

/-- Shortest path pumping in a finite `FLTS`: any path between `s` and `t` can be shortened to
length `< Fintype.card S`. -/
theorem exists_short_mtr {S Symbol : Type*} [Fintype S] (M : FLTS S Symbol) {s t : S}
    {w : List Symbol} (hw : M.mtr s w = t) :
    ∃ w' : List Symbol, w'.length < Fintype.card S ∧ M.mtr s w' = t := by
  classical
  have hex : ∃ n, ∃ w' : List Symbol, w'.length = n ∧ M.mtr s w' = t := ⟨w.length, w, rfl, hw⟩
  set n := Nat.find hex
  obtain ⟨w', hwlen, hwmtr⟩ := Nat.find_spec hex
  refine ⟨w', ?_, hwmtr⟩
  by_contra hge
  push Not at hge
  have hcard : Fintype.card S < Fintype.card (Fin (n + 1)) := by simp; omega
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => M.mtr s (w'.take i.val)) hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hne.symm hab.symm (by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega)
  set w'' := w'.take a.val ++ w'.drop b.val
  have hw''_len : w''.length < n := by
    simp only [w'', List.length_append, List.length_take, List.length_drop, hwlen]
    omega
  have hw''_mtr : M.mtr s w'' = t := by
    have hsplit : w' = w'.take b.val ++ w'.drop b.val := (List.take_append_drop b.val w').symm
    rw [FLTS.mtr_append_eq, hab, ← FLTS.mtr_append_eq, ← hsplit, hwmtr]
  exact Nat.find_min hex hw''_len ⟨w'', rfl, hw''_mtr⟩

/-- Shortest nonempty path pumping in a finite `FLTS`: any nonempty path between `s` and `t` can
be shortened to length in `[1, Fintype.card S]`. -/
theorem exists_short_nonempty_mtr {S Symbol : Type*} [Fintype S] (M : FLTS S Symbol) {s t : S}
    {w : List Symbol} (hne : w ≠ []) (hw : M.mtr s w = t) :
    ∃ w' : List Symbol, 1 ≤ w'.length ∧ w'.length ≤ Fintype.card S ∧ M.mtr s w' = t := by
  rcases w with _ | ⟨a, rest⟩
  · exact absurd rfl hne
  · change M.mtr (M.tr s a) rest = t at hw
    obtain ⟨r', hrlen, hrmtr⟩ := exists_short_mtr M hw
    exact ⟨a :: r', by simp, by simp; omega, hrmtr⟩

/-- Necessary and sufficient criterion for FDFA non-emptiness (`main.tex:464`): `⟦F⟧` is nonempty
iff there exist `q`, `x ∈ Σ*`, and `y ∈ Σ+` such that `Q(x) = q`, `δ(q, y) = q`, and `P_q`
accepts `y`. -/
theorem nonempty_iff {Q Symbol : Type*} {P : Q → Type*} [Finite Q] (F : FDFA Q P Symbol) :
    F.language.Nonempty ↔
      ∃ (q : Q) (x y : List Symbol), y ≠ [] ∧
        F.leading.mtr F.leading.start x = q ∧
        F.leading.mtr q y = q ∧
        Acceptor.Accepts (F.progress q) y := by
  constructor
  · rintro ⟨p, hp⟩
    set xy := daNormalize F.leading p
    refine ⟨F.leading.mtr F.leading.start xy.pre, xy.pre, xy.per, xy.per_ne_nil, rfl,
      daNormalize_mtr_per F.leading p, (FDFA.accepts_iff F p).mp ((FDFA.mem_language F p).mp hp)⟩
  · rintro ⟨q, x, y, hy, hqx, hqy, hacc⟩
    let p : UpPair Symbol := ⟨x, y, hy⟩
    refine ⟨p, ?_⟩
    rw [FDFA.mem_language, F.accepts_of_loop p]
    · change Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start x)) y
      rwa [hqx]
    · simp only [p, FLTS.mtr_append_eq, hqx, hqy]

/-- Bounded-length non-emptiness criterion used by the `NL` search algorithm (`main.tex:466`). -/
theorem nonempty_iff_bounded {Q Symbol : Type*} {P : Q → Type*}
    [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    F.language.Nonempty ↔
      ∃ (q : Q) (x y : List Symbol), x.length < Fintype.card Q ∧
        1 ≤ y.length ∧ y.length ≤ Fintype.card Q * Fintype.card (P q) ∧
        F.leading.mtr F.leading.start x = q ∧
        F.leading.mtr q y = q ∧
        Acceptor.Accepts (F.progress q) y := by
  rw [F.nonempty_iff]
  constructor
  · rintro ⟨q, x, y, hy, hqx, hqy, hacc⟩
    obtain ⟨x', hxlen, hxmtr⟩ := exists_short_mtr F.leading.toFLTS hqx
    let M : FLTS (Q × P q) Symbol := (F.leading.prod (F.progress q).toDA).toFLTS
    have hprod : M.mtr (q, (F.progress q).start) y =
        (q, (F.progress q).mtr (F.progress q).start y) := by
      change (F.leading.prod (F.progress q).toDA).mtr (q, (F.progress q).start) y = _
      rw [DA.prod_mtr_eq, hqy]
    obtain ⟨y', hy1, hylen, hymtr⟩ := exists_short_nonempty_mtr M hy hprod
    rw [Fintype.card_prod] at hylen
    change (F.leading.prod (F.progress q).toDA).mtr (q, (F.progress q).start) y' = _ at hymtr
    rw [DA.prod_mtr_eq, Prod.mk.injEq] at hymtr
    refine ⟨q, x', y', hxlen, hy1, hylen, hxmtr, hymtr.1, ?_⟩
    change (F.progress q).mtr (F.progress q).start y' ∈ (F.progress q).accept
    rw [hymtr.2]
    exact hacc
  · rintro ⟨q, x, y, _, hy1, _, hqx, hqy, hacc⟩
    exact ⟨q, x, y, List.ne_nil_of_length_pos (by omega), hqx, hqy, hacc⟩

end FDFA

/-! ### Unsaturation Witness Bound (`thm:SaturationIsInPspace`, `main.tex:488-496`) -/

section SaturationWitness

variable {Q Symbol : Type*} {P : Q → Type*}

/-- Every ultimately periodic word `w` has a minimal eventual period `p ≥ 1` that divides every
eventual period of `w`. -/
private theorem exists_minimal_eventual_period (pair : UpPair Symbol) :
    let w := pair.toOmegaSequence
    ∃ p : ℕ, 1 ≤ p ∧ (∃ N, ∀ k ≥ N, w (k + p) = w k) ∧
      ∀ q : ℕ, 1 ≤ q → (∃ N', ∀ k ≥ N', w (k + q) = w k) → p ∣ q := by
  classical
  intro w
  have hex : ∃ p : ℕ, 1 ≤ p ∧ ∃ N, ∀ k ≥ N,
      pair.toOmegaSequence (k + p) = pair.toOmegaSequence k :=
    ⟨pair.per.length, pair.per_length_pos, pair.pre.length, fun k hk => by
      simpa using pair.toOmegaSequence_periodic hk 1⟩
  set p := Nat.find hex
  obtain ⟨hp1, N, hNp⟩ := Nat.find_spec hex
  refine ⟨p, hp1, ⟨N, hNp⟩, fun q hq1 ⟨N', hN'q⟩ => ?_⟩
  have hmul : ∀ m k, N ≤ k → pair.toOmegaSequence (k + m * p) = pair.toOmegaSequence k := by
    intro m
    induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hk
      rw [Nat.succ_mul, ← Nat.add_assoc, hNp _ (by omega), ih k hk]
  set r := q % p
  by_contra hndvd
  have hrpos : 1 ≤ r := by
    have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hrlt : r < p := Nat.mod_lt q (by omega)
  have hper_r : ∀ k ≥ max N N', pair.toOmegaSequence (k + r) = pair.toOmegaSequence k := by
    intro k hk
    have hkN : N ≤ k := le_trans (le_max_left N N') hk
    have hkN' : N' ≤ k := le_trans (le_max_right N N') hk
    have hdiv := Nat.div_add_mod q p
    have heq : k + r + (q / p) * p = k + q := by
      have : p * (q / p) = (q / p) * p := Nat.mul_comm _ _
      omega
    rw [← hmul (q / p) (k + r) (by omega), heq, hN'q k hkN']
  exact Nat.find_min hex hrlt ⟨hrpos, max N N', hper_r⟩

/-- A word of length `m * p` extracted from a `p`-periodic suffix of `w` is `repeatWord z m`,
where `z` is the `p`-letter slice at the start. -/
private theorem extract_eq_repeatWord_of_periodic {w : ωSequence Symbol} {p N pos : ℕ}
    (hp : 1 ≤ p) (hper : ∀ k ≥ N, w (k + p) = w k) (hpos : N ≤ pos) (m : ℕ) :
    w.extract pos (pos + m * p) = repeatWord (w.extract pos (pos + p)) m := by
  have hmul : ∀ t k, N ≤ k → w (k + t * p) = w k := by
    intro t
    induction t with
    | zero => intro k _; simp
    | succ t ih =>
      intro k hk
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih k hk]
  apply List.ext_getElem
  · simp [length_repeatWord]
  · intro i hi1 hi2
    have hz_len : (w.extract pos (pos + p)).length = p := by simp
    have hz_ne : w.extract pos (pos + p) ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [getElem_repeatWord hz_ne m i hi2]
    have hl : (w.extract pos (pos + m * p))[i] = w (pos + i) :=
      ωSequence.get_extract (xs := w) (m := pos) (n := pos + m * p) (k := i) (by
        simp at hi1; omega)
    have hrmod : i % (w.extract pos (pos + p)).length < pos + p - pos := by
      rw [hz_len]
      exact (Nat.mod_lt i (by omega)).trans_eq (by omega)
    have hr : (w.extract pos (pos + p))[i % (w.extract pos (pos + p)).length]'(Nat.mod_lt _
        (List.length_pos_iff.mpr hz_ne)) = w (pos + i % p) := by
      simpa [hz_len] using ωSequence.get_extract (xs := w) (m := pos) (n := pos + p)
        (k := i % (w.extract pos (pos + p)).length) hrmod
    rw [hl, hr]
    have hdiv := Nat.div_add_mod i p
    have heq : pos + i = (pos + i % p) + (i / p) * p := by
      have : p * (i / p) = (i / p) * p := Nat.mul_comm _ _
      omega
    rw [heq, hmul (i / p) (pos + i % p) (by omega)]

/-- Minimal cycle period of a state `q` under a deterministic word action `z`, given that
some positive power `z^m` fixes `q`. -/
private theorem exists_min_cycle_period {da : DA Q Symbol} {q : Q} {z : List Symbol} {m : ℕ}
    (hm : 1 ≤ m) (hfix : da.mtr q (repeatWord z m) = q) :
    ∃ d : ℕ, 1 ≤ d ∧ da.mtr q (repeatWord z d) = q ∧
      ∀ t : ℕ, 1 ≤ t → da.mtr q (repeatWord z t) = q → d ∣ t := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ da.mtr q (repeatWord z d) = q := ⟨m, hm, hfix⟩
  set d := Nat.find hex
  obtain ⟨hd1, hd_fix⟩ := Nat.find_spec hex
  have hdmul : ∀ c, da.mtr q (repeatWord z (c * d)) = q := by
    intro c
    induction c with
    | zero => simp [FLTS.mtr_nil_eq]
    | succ c ih => rw [Nat.succ_mul, repeatWord_add, FLTS.mtr_append_eq, ih, hd_fix]
  refine ⟨d, hd1, hd_fix, fun t ht1 ht_fix => ?_⟩
  by_contra hndvd
  set r := t % d
  have hrpos : 1 ≤ r := by
    have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hrlt : r < d := Nat.mod_lt t (by omega)
  have hdiv := Nat.div_add_mod t d
  have hr_fix : da.mtr q (repeatWord z r) = q := by
    have heq : t = (t / d) * d + r := by
      have : d * (t / d) = (t / d) * d := Nat.mul_comm _ _
      omega
    rw [heq, repeatWord_add, FLTS.mtr_append_eq, hdmul (t / d)] at ht_fix
    exact ht_fix
  exact Nat.find_min hex hrlt ⟨hrpos, hr_fix⟩

private theorem mtr_repeatWord_of_fix {da : DA Q Symbol} {q : Q} {w : List Symbol}
    (hfix : da.mtr q w = q) (m : ℕ) : da.mtr q (repeatWord w m) = q := by
  rw [mtr_repeatWord]
  induction m with
  | zero => rfl
  | succ c ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Unbounded structural characterization of unsaturation (`main.tex:490-493`):
`¬ F.IsSaturated` iff there exist `q, q'`, prefix `u` reaching `q`, words `v', v''` with
`v' ++ v'' ≠ []`, `δ(q, v') = q'`, `δ(q', v'') = q`, and `l, r ≥ 1` (`≤ k`) such that
`P_q` accepts `(v' v'')^l` and `P_{q'}` rejects `(v'' v')^r`. -/
theorem FDFA.not_isSaturated_iff_cycle [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    ¬ F.IsSaturated ↔
      ∃ (q q' : Q) (u v' v'' : List Symbol) (l r : ℕ),
        u.length < Fintype.card Q ∧
        v' ++ v'' ≠ [] ∧
        1 ≤ l ∧ l ≤ Fintype.card (P q) ∧
        1 ≤ r ∧ r ≤ Fintype.card (P q') ∧
        F.leading.mtr F.leading.start u = q ∧
        F.leading.mtr q v' = q' ∧
        F.leading.mtr q' v'' = q ∧
        Acceptor.Accepts (F.progress q) (repeatWord (v' ++ v'') l) ∧
        ¬ Acceptor.Accepts (F.progress q') (repeatWord (v'' ++ v') r) := by
  constructor
  · intro hnsat
    rw [FDFA.isSaturated_iff] at hnsat
    push Not at hnsat
    obtain ⟨p₁, p₂, heq, hdiff⟩ := hnsat
    have hcases : ∃ a₁ a₂ : UpPair Symbol,
        a₁.toOmegaSequence = a₂.toOmegaSequence ∧ a₁ ∈ F.language ∧ a₂ ∉ F.language := by
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p₁, p₂, heq, h1, h2⟩
      · exact ⟨p₂, p₁, heq.symm, h2, h1⟩
    obtain ⟨a₁, a₂, haeq, ha1, ha2⟩ := hcases
    set x₁ := daNormalize F.leading a₁
    set x₂ := daNormalize F.leading a₂
    have hx_eq : x₁.toOmegaSequence = x₂.toOmegaSequence :=
      (daNormalize_toOmegaSequence F.leading a₁).trans
        (haeq.trans (daNormalize_toOmegaSequence F.leading a₂).symm)
    set q := F.leading.mtr F.leading.start x₁.pre
    set q' := F.leading.mtr F.leading.start x₂.pre
    have hq_loop : F.leading.mtr q x₁.per = q := daNormalize_mtr_per F.leading a₁
    have hq'_loop : F.leading.mtr q' x₂.per = q' := daNormalize_mtr_per F.leading a₂
    have hacc1 : Acceptor.Accepts (F.progress q) x₁.per :=
      (FDFA.accepts_iff F a₁).mp ((FDFA.mem_language F a₁).mp ha1)
    have hacc2 : ¬ Acceptor.Accepts (F.progress q') x₂.per := fun h =>
      ha2 ((FDFA.mem_language F a₂).mpr ((FDFA.accepts_iff F a₂).mpr h))
    set w := x₁.toOmegaSequence
    obtain ⟨p, hp1, ⟨N, hNp⟩, hp_dvd⟩ := exists_minimal_eventual_period x₁
    have h1_per : ∃ N₁, ∀ k ≥ N₁, w (k + x₁.per.length) = w k :=
      ⟨x₁.pre.length, fun k hk => by simpa using x₁.toOmegaSequence_periodic hk 1⟩
    have h2_per : ∃ N₂, ∀ k ≥ N₂, w (k + x₂.per.length) = w k :=
      ⟨x₂.pre.length, fun k hk => by
        have := x₂.toOmegaSequence_periodic hk 1
        simpa [w, hx_eq] using this⟩
    obtain ⟨m₁, hm₁⟩ := hp_dvd x₁.per.length x₁.per_length_pos h1_per
    obtain ⟨m₂, hm₂⟩ := hp_dvd x₂.per.length x₂.per_length_pos h2_per
    have hm₁_pos : 1 ≤ m₁ := by
      have hlen := x₁.per_length_pos
      rcases m₁ with _ | m₁
      · rw [Nat.mul_zero] at hm₁; omega
      · omega
    have hm₂_pos : 1 ≤ m₂ := by
      have hlen := x₂.per_length_pos
      rcases m₂ with _ | m₂
      · rw [Nat.mul_zero] at hm₂; omega
      · omega
    set pos₁ := x₁.pre.length + N * x₁.per.length
    have hpos₁_ge : N ≤ pos₁ := by
      have := x₁.per_length_pos
      have : N ≤ N * x₁.per.length := Nat.le_mul_of_pos_right N this
      omega
    set pos₂ := x₂.pre.length + pos₁ * x₂.per.length
    have hpos₂_ge : pos₁ ≤ pos₂ := by
      have := x₂.per_length_pos
      have : pos₁ ≤ pos₁ * x₂.per.length := Nat.le_mul_of_pos_right pos₁ this
      omega
    set z₁ := w.extract pos₁ (pos₁ + p)
    set z₂ := w.extract pos₂ (pos₂ + p)
    have hz₁_len : z₁.length = p := by simp [z₁]
    have hz₁_ne : z₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hx₁_eq_rep : x₁.per = repeatWord z₁ m₁ := by
      have hextr : x₁.per = w.extract pos₁ (pos₁ + x₁.per.length) := by
        have hper := x₁.extract_toOmegaSequence_period N
        have hidx : x₁.pre.length + (N + 1) * x₁.per.length = pos₁ + x₁.per.length := by
          simp only [pos₁]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hidx] at hper
        exact hper.symm
      rw [hextr, hm₁, Nat.mul_comm p m₁]
      exact extract_eq_repeatWord_of_periodic hp1 hNp hpos₁_ge m₁
    have hx₂_eq_rep : x₂.per = repeatWord z₂ m₂ := by
      have hextr : x₂.per = w.extract pos₂ (pos₂ + x₂.per.length) := by
        have hper := x₂.extract_toOmegaSequence_period pos₁
        have hidx : x₂.pre.length + (pos₁ + 1) * x₂.per.length = pos₂ + x₂.per.length := by
          simp only [pos₂]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hidx] at hper
        simpa [w, hx_eq] using hper.symm
      rw [hextr, hm₂, Nat.mul_comm p m₂]
      exact extract_eq_repeatWord_of_periodic hp1 hNp (le_trans hpos₁_ge hpos₂_ge) m₂
    set diff := pos₂ - pos₁
    set t := diff / p
    set s := diff % p
    have hs_lt : s < p := Nat.mod_lt diff (by omega)
    have hdiff_eq : pos₂ = pos₁ + t * p + s := by
      have hdiv : p * t + s = diff := Nat.div_add_mod diff p
      have hcomm : p * t = t * p := Nat.mul_comm p t
      omega
    set z_a := z₁.take s
    set z_b := z₁.drop s
    have hz₁_split : z₁ = z_a ++ z_b := (List.take_append_drop s z₁).symm
    have hmul_per : ∀ c k, N ≤ k → w (k + c * p) = w k := by
      intro c
      induction c with
      | zero => intro k _; simp
      | succ c ih =>
        intro k hk
        rw [Nat.succ_mul, ← Nat.add_assoc, hNp _ (by omega), ih k hk]
    have hz₂_eq : z₂ = z_b ++ z_a := by
      apply List.ext_getElem
      · simp [z₂, z_a, z_b, hz₁_len]; omega
      · intro i hi1 hi2
        have hget2 : z₂[i] = w (pos₂ + i) :=
          ωSequence.get_extract (xs := w) (m := pos₂) (n := pos₂ + p) (k := i) (by
            simp [z₂] at hi1; omega)
        rw [hget2, hdiff_eq]
        have hzblen : z_b.length = p - s := by simp [z_b, hz₁_len]
        by_cases hlt : i < z_b.length
        · rw [List.getElem_append_left hlt]
          have hgetb : z_b[i] = w (pos₁ + (s + i)) := by
            simp only [z_b, List.getElem_drop]
            exact ωSequence.get_extract (xs := w) (m := pos₁) (n := pos₁ + p) (k := s + i)
              (by omega)
          rw [hgetb]
          have hrew : pos₁ + t * p + s + i = (pos₁ + (s + i)) + t * p := by omega
          rw [hrew, hmul_per t _ (by omega)]
        · have hge : z_b.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hge]
          have hgeta : z_a[i - z_b.length]'(by simp [z_a, hz₁_len, hzblen] at hi2 ⊢; omega) =
              w (pos₁ + (i - (p - s))) := by
            simp only [z_a, List.getElem_take, hzblen]
            exact ωSequence.get_extract (xs := w) (m := pos₁) (n := pos₁ + p)
              (k := i - (p - s)) (by simp [z₂] at hi1; omega)
          rw [hgeta]
          have hrew : pos₁ + t * p + s + i = (pos₁ + (i - (p - s))) + (t + 1) * p := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hrew, hmul_per (t + 1) _ (by omega)]
    have hstep_to_q' : F.leading.mtr q (repeatWord z₁ t ++ z_a) = q' := by
      have hseg : w.extract pos₁ pos₂ = repeatWord z₁ t ++ z_a := by
        have hsplit : w.extract pos₁ pos₂ =
            w.extract pos₁ (pos₁ + t * p) ++ w.extract (pos₁ + t * p) pos₂ :=
          (ωSequence.append_extract_extract (by omega) (by omega)).symm
        rw [hsplit, extract_eq_repeatWord_of_periodic hp1 hNp hpos₁_ge t]
        congr 1
        apply List.ext_getElem
        · simp [z_a, hz₁_len]; omega
        · intro i hi1 hi2
          have hl : (w.extract (pos₁ + t * p) pos₂)[i] = w (pos₁ + t * p + i) :=
            ωSequence.get_extract (xs := w) (m := pos₁ + t * p) (n := pos₂) (k := i) (by
              simp at hi1; omega)
          have hr : z_a[i] = w (pos₁ + i) := by
            simp only [z_a, List.getElem_take]
            exact ωSequence.get_extract (xs := w) (m := pos₁) (n := pos₁ + p) (k := i) (by
              simp [z_a, hz₁_len] at hi2; omega)
          rw [hl, hr, show pos₁ + t * p + i = (pos₁ + i) + t * p by omega,
            hmul_per t _ (by omega)]
      have hq_pos1 : F.leading.mtr F.leading.start (w.extract 0 pos₁) = q := by
        have hextr := x₁.extract_toOmegaSequence_prefix_repeat N
        change w.extract 0 pos₁ = x₁.pre ++ repeatWord x₁.per N at hextr
        rw [hextr, FLTS.mtr_append_eq, mtr_repeatWord]
        have hfix : ∀ c, (fun s => F.leading.mtr s x₁.per)^[c] q = q := by
          intro c
          induction c with
          | zero => rfl
          | succ c ih => rw [Function.iterate_succ_apply', ih, hq_loop]
        exact hfix N
      have hq'_pos2 : F.leading.mtr F.leading.start (w.extract 0 pos₂) = q' := by
        have hextr := x₂.extract_toOmegaSequence_prefix_repeat pos₁
        rw [← hx_eq] at hextr
        change w.extract 0 pos₂ = x₂.pre ++ repeatWord x₂.per pos₁ at hextr
        rw [hextr, FLTS.mtr_append_eq, mtr_repeatWord]
        have hfix : ∀ c, (fun s => F.leading.mtr s x₂.per)^[c] q' = q' := by
          intro c
          induction c with
          | zero => rfl
          | succ c ih => rw [Function.iterate_succ_apply', ih, hq'_loop]
        exact hfix pos₁
      have hconcat : w.extract 0 pos₂ = w.extract 0 pos₁ ++ w.extract pos₁ pos₂ :=
        (ωSequence.append_extract_extract (Nat.zero_le pos₁) hpos₂_ge).symm
      rw [← hseg, ← hq_pos1, ← FLTS.mtr_append_eq, ← hconcat, hq'_pos2]
    obtain ⟨d₁, hd₁_pos, hd₁_fix, hd₁_dvd⟩ :=
      exists_min_cycle_period hm₁_pos (hx₁_eq_rep ▸ hq_loop)
    obtain ⟨d₂, hd₂_pos, hd₂_fix, hd₂_dvd⟩ :=
      exists_min_cycle_period hm₂_pos (hx₂_eq_rep ▸ hq'_loop)
    have hd₂_dvd_d₁ : d₂ ∣ d₁ := by
      refine hd₂_dvd d₁ hd₁_pos ?_
      rw [← hstep_to_q', ← FLTS.mtr_append_eq, List.append_assoc, hz₂_eq,
        append_repeatWord_rotate, ← hz₁_split, ← List.append_assoc, ← repeatWord_add,
        Nat.add_comm t d₁, repeatWord_add, List.append_assoc, FLTS.mtr_append_eq, hd₁_fix,
        hstep_to_q']
    have hd₁_dvd_d₂ : d₁ ∣ d₂ := by
      have hback : F.leading.mtr q' (z_b ++ repeatWord z₁ (d₁ - 1 - t % d₁)) = q := by
        rw [← hstep_to_q', ← FLTS.mtr_append_eq, List.append_assoc, ← List.append_assoc z_a,
          ← hz₁_split, ← repeatWord_succ, ← repeatWord_add]
        have hsum : t + (d₁ - 1 - t % d₁ + 1) = (t / d₁ + 1) * d₁ := by
          have hdiv := Nat.div_add_mod t d₁
          have hmod : t % d₁ < d₁ := Nat.mod_lt t (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / d₁) d₁]
          omega
        rw [hsum, Nat.mul_comm, repeatWord_mul]
        exact mtr_repeatWord_of_fix hd₁_fix (t / d₁ + 1)
      refine hd₁_dvd d₂ hd₂_pos ?_
      have hcomm_zb : z_b ++ repeatWord z₁ d₂ = repeatWord z₂ d₂ ++ z_b := by
        rw [hz₁_split, hz₂_eq, append_repeatWord_rotate]
      rw [← hback, ← FLTS.mtr_append_eq, List.append_assoc, ← repeatWord_add,
        Nat.add_comm (d₁ - 1 - t % d₁) d₂, repeatWord_add, ← List.append_assoc,
        hcomm_zb, List.append_assoc, FLTS.mtr_append_eq, hd₂_fix, hback]
    have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd₁_dvd_d₂ hd₂_dvd_d₁
    set v' := repeatWord z₁ (t % d₁) ++ z_a
    set v'' := z_b ++ repeatWord z₁ (d₁ - 1 - t % d₁)
    have hv'v'' : v' ++ v'' = repeatWord z₁ d₁ := by
      simp only [v', v'', List.append_assoc]
      rw [← List.append_assoc z_a z_b, ← hz₁_split, ← repeatWord_succ, ← repeatWord_add]
      have hmod : t % d₁ < d₁ := Nat.mod_lt t (by omega)
      congr 1
      omega
    have hv''v' : v'' ++ v' = repeatWord z₂ d₁ := by
      have hcomm_zb : z_b ++ repeatWord z₁ (d₁ - 1 - t % d₁ + t % d₁) =
          repeatWord z₂ (d₁ - 1 - t % d₁ + t % d₁) ++ z_b := by
        rw [hz₁_split, hz₂_eq, append_repeatWord_rotate]
      calc v'' ++ v'
          = z_b ++ repeatWord z₁ (d₁ - 1 - t % d₁ + t % d₁) ++ z_a := by
            simp only [v', v'', repeatWord_add, List.append_assoc]
        _ = repeatWord z₂ (d₁ - 1 - t % d₁ + t % d₁) ++ (z_b ++ z_a) := by
            rw [hcomm_zb, List.append_assoc]
        _ = repeatWord z₂ (d₁ - 1 - t % d₁ + t % d₁ + 1) := by
            rw [← hz₂_eq, ← repeatWord_succ_right]
        _ = repeatWord z₂ d₁ := by
            have hmod : t % d₁ < d₁ := Nat.mod_lt t (by omega)
            congr 1; omega
    have hv_ne : v' ++ v'' ≠ [] := hv'v'' ▸ repeatWord_ne_nil hz₁_ne hd₁_pos
    have hqv' : F.leading.mtr q v' = q' := by
      have hdiv := Nat.div_add_mod t d₁
      have heq : t = (t / d₁) * d₁ + t % d₁ := by
        have : d₁ * (t / d₁) = (t / d₁) * d₁ := Nat.mul_comm _ _
        omega
      have hmul_fix : F.leading.mtr q (repeatWord z₁ (t / d₁ * d₁)) = q := by
        rw [Nat.mul_comm, repeatWord_mul]
        exact mtr_repeatWord_of_fix hd₁_fix (t / d₁)
      calc F.leading.mtr q v'
          = F.leading.mtr (F.leading.mtr q (repeatWord z₁ (t / d₁ * d₁))) v' := by rw [hmul_fix]
        _ = F.leading.mtr q (repeatWord z₁ (t / d₁ * d₁) ++ v') := FLTS.mtr_append_eq.symm
        _ = F.leading.mtr q (repeatWord z₁ t ++ z_a) := by
            simp only [v', ← List.append_assoc, ← repeatWord_add, ← heq]
        _ = q' := hstep_to_q'
    have hq'v'' : F.leading.mtr q' v'' = q := by
      rw [← hqv', ← FLTS.mtr_append_eq, hv'v'', hd₁_fix]
    obtain ⟨l₀, hl₀⟩ := hd₁_dvd m₁ hm₁_pos (hx₁_eq_rep ▸ hq_loop)
    obtain ⟨r₀, hr₀⟩ := hd₂_dvd m₂ hm₂_pos (hx₂_eq_rep ▸ hq'_loop)
    have hl₀_pos : 1 ≤ l₀ := by rcases l₀ with _ | l₀ <;> simp_all
    have hr₀_pos : 1 ≤ r₀ := by rcases r₀ with _ | r₀ <;> simp_all
    have hacc1_pow : Acceptor.Accepts (F.progress q) (repeatWord (v' ++ v'') l₀) := by
      rwa [hv'v'', ← repeatWord_mul, ← hl₀, ← hx₁_eq_rep]
    have hacc2_pow : ¬ Acceptor.Accepts (F.progress q') (repeatWord (v'' ++ v') r₀) := by
      rwa [hv''v', ← repeatWord_mul, hd_eq, ← hr₀, ← hx₂_eq_rep]
    let M₁ : FLTS (P q) Unit := ⟨fun p _ => (F.progress q).mtr p (v' ++ v'')⟩
    have hM₁_rep : ∀ (c : ℕ) (p₀ : P q), M₁.mtr p₀ (List.replicate c ()) =
        (F.progress q).mtr p₀ (repeatWord (v' ++ v'') c) := by
      intro c
      induction c with
      | zero => intro p₀; simp [FLTS.mtr_nil_eq, repeatWord_zero]
      | succ c ih =>
        intro p₀
        rw [List.replicate_succ, repeatWord_succ, FLTS.mtr_append_eq]
        exact ih _
    have hM₁ : M₁.mtr (F.progress q).start (List.replicate l₀ ()) =
        (F.progress q).mtr (F.progress q).start (repeatWord (v' ++ v'') l₀) := hM₁_rep l₀ _
    have hrep_l₀_ne : List.replicate l₀ () ≠ [] := by
      rcases l₀ with _ | l₀
      · omega
      · simp
    obtain ⟨wl, hwl1, hwl_le, hwl_mtr⟩ := FDFA.exists_short_nonempty_mtr M₁ hrep_l₀_ne hM₁
    have hwl_eq : wl = List.replicate wl.length () :=
      List.ext_getElem (by simp) fun _ _ _ => rfl
    have hM₁_wl : M₁.mtr (F.progress q).start wl =
        (F.progress q).mtr (F.progress q).start (repeatWord (v' ++ v'') wl.length) := by
      conv_lhs => rw [hwl_eq]
      exact hM₁_rep wl.length _
    have hacc1_short : Acceptor.Accepts (F.progress q) (repeatWord (v' ++ v'') wl.length) := by
      change (F.progress q).mtr (F.progress q).start (repeatWord (v' ++ v'') wl.length) ∈
        (F.progress q).accept
      rw [← hM₁_wl, hwl_mtr]
      exact hacc1_pow
    let M₂ : FLTS (P q') Unit := ⟨fun p _ => (F.progress q').mtr p (v'' ++ v')⟩
    have hM₂_rep : ∀ (c : ℕ) (p₀ : P q'), M₂.mtr p₀ (List.replicate c ()) =
        (F.progress q').mtr p₀ (repeatWord (v'' ++ v') c) := by
      intro c
      induction c with
      | zero => intro p₀; simp [FLTS.mtr_nil_eq, repeatWord_zero]
      | succ c ih =>
        intro p₀
        rw [List.replicate_succ, repeatWord_succ, FLTS.mtr_append_eq]
        exact ih _
    have hM₂ : M₂.mtr (F.progress q').start (List.replicate r₀ ()) =
        (F.progress q').mtr (F.progress q').start (repeatWord (v'' ++ v') r₀) := hM₂_rep r₀ _
    have hrep_r₀_ne : List.replicate r₀ () ≠ [] := by
      rcases r₀ with _ | r₀
      · omega
      · simp
    obtain ⟨wr, hwr1, hwr_le, hwr_mtr⟩ := FDFA.exists_short_nonempty_mtr M₂ hrep_r₀_ne hM₂
    have hwr_eq : wr = List.replicate wr.length () :=
      List.ext_getElem (by simp) fun _ _ _ => rfl
    have hM₂_wr : M₂.mtr (F.progress q').start wr =
        (F.progress q').mtr (F.progress q').start (repeatWord (v'' ++ v') wr.length) := by
      conv_lhs => rw [hwr_eq]
      exact hM₂_rep wr.length _
    have hacc2_short : ¬ Acceptor.Accepts (F.progress q') (repeatWord (v'' ++ v') wr.length) := by
      change (F.progress q').mtr (F.progress q').start (repeatWord (v'' ++ v') wr.length) ∉
        (F.progress q').accept
      rw [← hM₂_wr, hwr_mtr]
      exact hacc2_pow
    obtain ⟨u, hulen, humtr⟩ :=
      FDFA.exists_short_mtr F.leading.toFLTS
        (show F.leading.mtr F.leading.start x₁.pre = q from rfl)
    exact ⟨q, q', u, v', v'', wl.length, wr.length, hulen, hv_ne, hwl1, hwl_le, hwr1, hwr_le,
      humtr, hqv', hq'v'', hacc1_short, hacc2_short⟩
  · rintro ⟨q, q', u, v', v'', l, r, _, hv_ne, hl1, _, hr1, _, hu, hqv', hq'v'', hacc1, hacc2⟩
    intro hsat
    let p₁ : UpPair Symbol := ⟨u, repeatWord (v' ++ v'') l, repeatWord_ne_nil hv_ne hl1⟩
    let p₂ : UpPair Symbol := ⟨u ++ v', repeatWord (v'' ++ v') r,
      repeatWord_ne_nil (rotate_ne_nil hv_ne) hr1⟩
    have heq : p₁.toOmegaSequence = p₂.toOmegaSequence := by
      have h1 := UpPair.toOmegaSequence_shift_repeat ⟨u, v' ++ v'', hv_ne⟩ 0 hl1
      simp only [repeatWord_zero, List.append_nil] at h1
      have h2 := UpPair.toOmegaSequence_rotate u v' v'' hv_ne 0 hr1
      simp only [repeatWord_zero, List.append_nil] at h2
      exact h1.trans h2.symm
    have hloop_v'v'' : F.leading.mtr q (v' ++ v'') = q := by
      rw [FLTS.mtr_append_eq, hqv', hq'v'']
    have hloop_v''v' : F.leading.mtr q' (v'' ++ v') = q' := by
      rw [FLTS.mtr_append_eq, hq'v'', hqv']
    have hfix_l : F.leading.mtr q (repeatWord (v' ++ v'') l) = q :=
      mtr_repeatWord_of_fix hloop_v'v'' l
    have hfix_r : F.leading.mtr q' (repeatWord (v'' ++ v') r) = q' :=
      mtr_repeatWord_of_fix hloop_v''v' r
    have hp₁_loop : F.leading.mtr F.leading.start p₁.pre =
        F.leading.mtr F.leading.start (p₁.pre ++ p₁.per) := by
      simp only [p₁, FLTS.mtr_append_eq, hu, hfix_l]
    have hp₂_loop : F.leading.mtr F.leading.start p₂.pre =
        F.leading.mtr F.leading.start (p₂.pre ++ p₂.per) := by
      simp only [p₂, FLTS.mtr_append_eq, hu, hqv', hfix_r]
    have hp₁_mem : p₁ ∈ F.language := by
      rw [FDFA.mem_language, F.accepts_of_loop p₁ hp₁_loop]
      change Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start u)) _
      rwa [hu]
    have hp₂_nmem : p₂ ∉ F.language := by
      rw [FDFA.mem_language, F.accepts_of_loop p₂ hp₂_loop]
      change ¬ Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start (u ++ v'))) _
      rw [FLTS.mtr_append_eq, hu, hqv']
      exact hacc2
    exact hp₂_nmem ((hsat.mem_iff heq).mp hp₁_mem)

/-- **Unsaturation small-witness theorem (`thm:SaturationIsInPspace`, `main.tex:488-496`)**:
if an FDFA `F` of size `(n, k)` is unsaturated, there exist `u, v', v''` with `|u| ≤ n`,
`|v'|, |v''| ≤ n^n * k^(2*k)`, `v' ++ v'' ≠ []`, and `1 ≤ l, r ≤ k` witnessing unsaturation. -/
theorem FDFA.not_isSaturated_iff_bounded_witness [Fintype Q] [∀ q, Fintype (P q)]
    (F : FDFA Q P Symbol) :
    ¬ F.IsSaturated ↔
      ∃ (u v' v'' : List Symbol) (l r : ℕ) (hv : v' ++ v'' ≠ []) (hl1 : 1 ≤ l) (hr1 : 1 ≤ r),
        u.length ≤ F.size.1 ∧
        v'.length ≤ F.size.1 ^ F.size.1 * F.size.2 ^ (2 * F.size.2) ∧
        v''.length ≤ F.size.1 ^ F.size.1 * F.size.2 ^ (2 * F.size.2) ∧
        l ≤ F.size.2 ∧
        r ≤ F.size.2 ∧
        (⟨u, repeatWord (v' ++ v'') l, repeatWord_ne_nil hv hl1⟩ : UpPair Symbol) ∈ F.language ∧
        (⟨u ++ v', repeatWord (v'' ++ v') r,
          repeatWord_ne_nil (rotate_ne_nil hv) hr1⟩ : UpPair Symbol) ∉ F.language := by
  classical
  constructor
  · intro hnsat
    obtain ⟨q, q', u, v', v'', l, r, hulen, hv_ne, hl1, hl_le, hr1, hr_le, hu, hqv', hq'v'',
      hacc1, hacc2⟩ := F.not_isSaturated_iff_cycle.mp hnsat
    let X := (Q → Q) × (P q → P q) × (P q' → P q')
    let M : FLTS X Symbol :=
      ⟨fun χ a =>
        (fun s => F.leading.tr (χ.1 s) a,
         fun p => (F.progress q).tr (χ.2.1 p) a,
         fun p => (F.progress q').tr (χ.2.2 p) a)⟩
    let χ₀ : X := (id, id, id)
    have hM_mtr : ∀ (χ : X) (w : List Symbol),
        M.mtr χ w =
          (fun s => F.leading.mtr (χ.1 s) w,
           fun p => (F.progress q).mtr (χ.2.1 p) w,
           fun p => (F.progress q').mtr (χ.2.2 p) w) := by
      intro χ w
      induction w generalizing χ with
      | nil => simp [FLTS.mtr_nil_eq]
      | cons a rest ih => exact ih (M.tr χ a)
    have hcardX : Fintype.card X ≤ F.size.1 ^ F.size.1 * F.size.2 ^ (2 * F.size.2) := by
      simp only [X, Fintype.card_prod, Fintype.card_fun, FDFA.size_fst, FDFA.size_snd]
      have hk1 : Fintype.card (P q) ≤ Finset.univ.sup fun s : Q => Fintype.card (P s) :=
        Finset.le_sup (f := fun s : Q => Fintype.card (P s)) (Finset.mem_univ q)
      have hk2 : Fintype.card (P q') ≤ Finset.univ.sup fun s : Q => Fintype.card (P s) :=
        Finset.le_sup (f := fun s : Q => Fintype.card (P s)) (Finset.mem_univ q')
      set k := Finset.univ.sup fun s : Q => Fintype.card (P s)
      have hp1 : Fintype.card (P q) ^ Fintype.card (P q) ≤ k ^ k :=
        (Nat.pow_le_pow_left hk1 _).trans
          (by
            rcases Nat.eq_zero_or_pos k with hk0 | hkpos
            · have : Fintype.card (P q) = 0 := by omega
              simp [hk0, this]
            · exact Nat.pow_le_pow_right hkpos hk1)
      have hp2 : Fintype.card (P q') ^ Fintype.card (P q') ≤ k ^ k :=
        (Nat.pow_le_pow_left hk2 _).trans
          (by
            rcases Nat.eq_zero_or_pos k with hk0 | hkpos
            · have : Fintype.card (P q') = 0 := by omega
              simp [hk0, this]
            · exact Nat.pow_le_pow_right hkpos hk2)
      calc Fintype.card Q ^ Fintype.card Q *
            (Fintype.card (P q) ^ Fintype.card (P q) *
              Fintype.card (P q') ^ Fintype.card (P q'))
          ≤ Fintype.card Q ^ Fintype.card Q * (k ^ k * k ^ k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hp1 hp2)
        _ = Fintype.card Q ^ Fintype.card Q * k ^ (2 * k) := by
            rw [← Nat.pow_add, two_mul]
    have hshort (w : List Symbol) :
        (w = [] → ∃ y : List Symbol, y.length ≤ Fintype.card X ∧ M.mtr χ₀ y = M.mtr χ₀ w) ∧
        (w ≠ [] → ∃ y : List Symbol, 1 ≤ y.length ∧ y.length ≤ Fintype.card X ∧
          M.mtr χ₀ y = M.mtr χ₀ w) := by
      refine ⟨fun h => ⟨[], by simp, by simp [h, FLTS.mtr_nil_eq]⟩, fun hne => ?_⟩
      exact FDFA.exists_short_nonempty_mtr M hne rfl
    have hex_y : ∃ y' y'' : List Symbol,
        y'.length ≤ Fintype.card X ∧ y''.length ≤ Fintype.card X ∧
        y' ++ y'' ≠ [] ∧ M.mtr χ₀ y' = M.mtr χ₀ v' ∧ M.mtr χ₀ y'' = M.mtr χ₀ v'' := by
      by_cases hv' : v' = []
      · have hv'' : v'' ≠ [] := by intro h; exact hv_ne (by simp [hv', h])
        obtain ⟨y'', hy''1, hy''_le, hy''_eq⟩ := (hshort v'').2 hv''
        exact ⟨[], y'', Nat.zero_le _, hy''_le,
          by simpa using List.ne_nil_of_length_pos (by omega : 0 < y''.length),
          by simp [hv'], hy''_eq⟩
      · obtain ⟨y', hy'1, hy'_le, hy'_eq⟩ := (hshort v').2 hv'
        by_cases hv'' : v'' = []
        · exact ⟨y', [], hy'_le, Nat.zero_le _,
            by simpa using List.ne_nil_of_length_pos (by omega : 0 < y'.length),
            hy'_eq, by simp [hv'']⟩
        · obtain ⟨y'', _, hy''_le, hy''_eq⟩ := (hshort v'').2 hv''
          exact ⟨y', y'', hy'_le, hy''_le,
            List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos (by omega)) _,
            hy'_eq, hy''_eq⟩
    obtain ⟨y', y'', hy'_le, hy''_le, hy_ne, hmy', hmy''⟩ := hex_y
    have hmy'_eq :
        ((fun s => F.leading.mtr s y'), (fun p => (F.progress q).mtr p y'),
          (fun p => (F.progress q').mtr p y')) =
        ((fun s => F.leading.mtr s v'), (fun p => (F.progress q).mtr p v'),
          (fun p => (F.progress q').mtr p v')) := by
      rw [hM_mtr, hM_mtr] at hmy'
      exact hmy'
    have hmy''_eq :
        ((fun s => F.leading.mtr s y''), (fun p => (F.progress q).mtr p y''),
          (fun p => (F.progress q').mtr p y'')) =
        ((fun s => F.leading.mtr s v''), (fun p => (F.progress q).mtr p v''),
          (fun p => (F.progress q').mtr p v'')) := by
      rw [hM_mtr, hM_mtr] at hmy''
      exact hmy''
    have hsame_Q1 : ∀ s, F.leading.mtr s y' = F.leading.mtr s v' := fun s =>
      congrFun (congrArg Prod.fst hmy'_eq) s
    have hsame_Q2 : ∀ s, F.leading.mtr s y'' = F.leading.mtr s v'' := fun s =>
      congrFun (congrArg Prod.fst hmy''_eq) s
    have hsame_P1' : ∀ p, (F.progress q).mtr p y' = (F.progress q).mtr p v' := fun p =>
      congrFun (congrArg (fun x : X => x.2.1) hmy'_eq) p
    have hsame_P1'' : ∀ p, (F.progress q).mtr p y'' = (F.progress q).mtr p v'' := fun p =>
      congrFun (congrArg (fun x : X => x.2.1) hmy''_eq) p
    have hsame_P2' : ∀ p, (F.progress q').mtr p y' = (F.progress q').mtr p v' := fun p =>
      congrFun (congrArg (fun x : X => x.2.2) hmy'_eq) p
    have hsame_P2'' : ∀ p, (F.progress q').mtr p y'' = (F.progress q').mtr p v'' := fun p =>
      congrFun (congrArg (fun x : X => x.2.2) hmy''_eq) p
    have hqy' : F.leading.mtr q y' = q' := (hsame_Q1 q).trans hqv'
    have hq'y'' : F.leading.mtr q' y'' = q := (hsame_Q2 q').trans hq'v''
    have hP1_eq : (F.progress q).mtr (F.progress q).start (repeatWord (y' ++ y'') l) =
        (F.progress q).mtr (F.progress q).start (repeatWord (v' ++ v'') l) := by
      rw [mtr_repeatWord, mtr_repeatWord]
      have hstep : (fun p => (F.progress q).mtr p (y' ++ y'')) =
          (fun p => (F.progress q).mtr p (v' ++ v'')) := by
        funext p
        simp only [FLTS.mtr_append_eq, hsame_P1', hsame_P1'']
      rw [hstep]
    have hP2_eq : (F.progress q').mtr (F.progress q').start (repeatWord (y'' ++ y') r) =
        (F.progress q').mtr (F.progress q').start (repeatWord (v'' ++ v') r) := by
      rw [mtr_repeatWord, mtr_repeatWord]
      have hstep : (fun p => (F.progress q').mtr p (y'' ++ y')) =
          (fun p => (F.progress q').mtr p (v'' ++ v')) := by
        funext p
        simp only [FLTS.mtr_append_eq, hsame_P2', hsame_P2'']
      rw [hstep]
    have hloop_y1 : F.leading.mtr q (repeatWord (y' ++ y'') l) = q :=
      mtr_repeatWord_of_fix (by rw [FLTS.mtr_append_eq, hqy', hq'y'']) l
    have hloop_y2 : F.leading.mtr q' (repeatWord (y'' ++ y') r) = q' :=
      mtr_repeatWord_of_fix (by rw [FLTS.mtr_append_eq, hq'y'', hqy']) r
    have hk1 : l ≤ F.size.2 := by
      rw [FDFA.size_snd]
      exact le_trans hl_le
        (Finset.le_sup (f := fun s : Q => Fintype.card (P s)) (Finset.mem_univ q))
    have hk2 : r ≤ F.size.2 := by
      rw [FDFA.size_snd]
      exact le_trans hr_le
        (Finset.le_sup (f := fun s : Q => Fintype.card (P s)) (Finset.mem_univ q'))
    have hu_le : u.length ≤ F.size.1 := by
      rw [FDFA.size_fst]; exact le_of_lt hulen
    refine ⟨u, y', y'', l, r, hy_ne, hl1, hr1, hu_le, le_trans hy'_le hcardX,
      le_trans hy''_le hcardX, hk1, hk2, ?_, ?_⟩
    · rw [FDFA.mem_language, F.accepts_of_loop]
      · change Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start u)) _
        rw [hu]
        change (F.progress q).mtr (F.progress q).start (repeatWord (y' ++ y'') l) ∈ _
        rw [hP1_eq]
        exact hacc1
      · simp [FLTS.mtr_append_eq, hu, hloop_y1]
    · rw [FDFA.mem_language, F.accepts_of_loop]
      · change ¬ Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start (u ++ y'))) _
        rw [FLTS.mtr_append_eq, hu, hqy']
        change (F.progress q').mtr (F.progress q').start (repeatWord (y'' ++ y') r) ∉ _
        rw [hP2_eq]
        exact hacc2
      · simp [FLTS.mtr_append_eq, hu, hqy', hloop_y2]
  · rintro ⟨u, v', v'', l, r, hv_ne, hl1, hr1, _, _, _, _, _, hmem, hnmem⟩ hsat
    let p₁ : UpPair Symbol := ⟨u, repeatWord (v' ++ v'') l, repeatWord_ne_nil hv_ne hl1⟩
    let p₂ : UpPair Symbol := ⟨u ++ v', repeatWord (v'' ++ v') r,
      repeatWord_ne_nil (rotate_ne_nil hv_ne) hr1⟩
    have heq : p₁.toOmegaSequence = p₂.toOmegaSequence := by
      have h1 := UpPair.toOmegaSequence_shift_repeat ⟨u, v' ++ v'', hv_ne⟩ 0 hl1
      simp only [repeatWord_zero, List.append_nil] at h1
      have h2 := UpPair.toOmegaSequence_rotate u v' v'' hv_ne 0 hr1
      simp only [repeatWord_zero, List.append_nil] at h2
      exact h1.trans h2.symm
    exact hnmem ((hsat.mem_iff heq).mp hmem)

end SaturationWitness

end Papers.arxiv_1612_08154
