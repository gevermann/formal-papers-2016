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

public import Papers.arxiv_1612_08154.BooleanOps
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Translations Between $\omega$-Automata and Saturated FDFAs

Formalization of Section 5.1 (deterministic $\omega$-automata to FDFAs) and Section 5.2 (FDFAs
to nondeterministic Büchi automata) of `arXiv:1612.08154`:

- **Theorem 6** (`thm:dba-to-fdfa`, `main.tex:528-545`): polynomial translation of a DBA or DCA
  with `n` states into a saturated FDFA of size `(n, 2 * n)` (`dbaToFDFA`, `dcaToFDFA`).
- **Theorem 7** (`thm:dpa-to-fdfa`, `main.tex:549-563`): polynomial translation of a DPA with
  `n` states and `k` colors into a saturated FDFA of size `(n, k * n)` (`dpaToFDFA`).
- **Lemma 2** (`lem:MN`, Calbrix–Nivat–Podelski, `main.tex:596-598`): if `M * N∗ = M` and
  `N * N∗ = N`, then an ultimately periodic word `w` lies in `M * N^ω` iff `w = u v^ω` for
  some `u ∈ M` and nonempty `v ∈ N` (`mem_hmul_omegaPow_iff_of_ultimatelyPeriodic`).
- **Theorem 9** (`thm:fdfa-to-nba`, `main.tex:602-631`): polynomial translation of a saturated
  FDFA of size `(n, k)` into an $\epsilon$-free NBA with `≤ 3 * n^2 * k^3` states (`fdfaToNBA`).
-/

public section

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.ωSequence Filter
open scoped Computability

/-! ### Helper: `infOcc` of a deterministic run on a self-normalized ultimately periodic word -/

section PeriodicRun

variable {Q Symbol : Type*}

/-- States visited by `da` along `xy.toOmegaSequence` from `xy.pre.length` onward are periodic
with period `xy.per.length` when `da(x) = da(x y)`. -/
theorem da_run_toOmegaSequence_add (da : DA Q Symbol) (xy : UpPair Symbol)
    (hloop : da.mtr da.start xy.pre = da.mtr da.start (xy.pre ++ xy.per))
    (m r : ℕ) (hr : r ≤ xy.per.length) :
    da.run xy.toOmegaSequence (xy.pre.length + m * xy.per.length + r) =
      da.mtr (da.mtr da.start xy.pre) (xy.per.take r) := by
  have hbase : da.mtr (da.mtr da.start xy.pre) (repeatWord xy.per m) =
      da.mtr da.start xy.pre := by
    rw [mtr_repeatWord]
    have hstep : da.mtr (da.mtr da.start xy.pre) xy.per = da.mtr da.start xy.pre := by
      rw [← FLTS.mtr_append_eq]; exact hloop.symm
    induction m with
    | zero => rfl
    | succ c ih => rw [Function.iterate_succ_apply', ih, hstep]
  rw [← DA.mtr_extract_eq_run]
  have hsplit : xy.toOmegaSequence.extract 0 (xy.pre.length + m * xy.per.length + r) =
      xy.toOmegaSequence.extract 0 (xy.pre.length + m * xy.per.length) ++
      xy.toOmegaSequence.extract (xy.pre.length + m * xy.per.length)
        (xy.pre.length + m * xy.per.length + r) :=
    (ωSequence.append_extract_extract (Nat.zero_le _) (Nat.le_add_right _ _)).symm
  have htake : xy.toOmegaSequence.extract (xy.pre.length + m * xy.per.length)
      (xy.pre.length + m * xy.per.length + r) = xy.per.take r := by
    have hfull := xy.extract_toOmegaSequence_period m
    have hlen : r ≤ xy.pre.length + (m + 1) * xy.per.length -
        (xy.pre.length + m * xy.per.length) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    conv_rhs => rw [← hfull]
    exact (ωSequence.take_extract hlen).symm
  rw [hsplit, xy.extract_toOmegaSequence_prefix_repeat m, htake, FLTS.mtr_append_eq,
    FLTS.mtr_append_eq, hbase]

/-- On a self-normalized pair `(x, y)` with `da(x) = da(x y) = q`, the set of states visited
infinitely often by `da` on `x y^ω` equals `{da.mtr q (y.take r) | 1 ≤ r ≤ y.length}`. -/
theorem da_infOcc_toOmegaSequence (da : DA Q Symbol) (xy : UpPair Symbol)
    (hloop : da.mtr da.start xy.pre = da.mtr da.start (xy.pre ++ xy.per)) :
    (da.run xy.toOmegaSequence).infOcc =
      {s | ∃ r, 1 ≤ r ∧ r ≤ xy.per.length ∧
        s = da.mtr (da.mtr da.start xy.pre) (xy.per.take r)} := by
  have hvpos := xy.per_length_pos
  ext s
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
  constructor
  · intro hfreq
    obtain ⟨k, hk, hks⟩ := hfreq (xy.pre.length + 1)
    set d := k - xy.pre.length
    have hd_pos : 1 ≤ d := by omega
    -- Write `d = m * L + r` with `1 ≤ r ≤ L`
    set L := xy.per.length
    set m := (d - 1) / L
    set r := (d - 1) % L + 1
    have hr1 : 1 ≤ r := by omega
    have hrL : r ≤ L := by
      have := Nat.mod_lt (d - 1) hvpos
      omega
    have hk_eq : k = xy.pre.length + m * L + r := by
      have hdiv : L * m + (d - 1) % L = d - 1 := Nat.div_add_mod (d - 1) L
      have hcomm : L * m = m * L := Nat.mul_comm _ _
      omega
    rw [hk_eq, da_run_toOmegaSequence_add da xy hloop m r hrL] at hks
    exact ⟨r, hr1, hrL, hks.symm⟩
  · rintro ⟨r, hr1, hrL, rfl⟩ N
    refine ⟨xy.pre.length + N * xy.per.length + r, ?_, ?_⟩
    · have : N ≤ N * xy.per.length := Nat.le_mul_of_pos_right N hvpos
      omega
    · exact da_run_toOmegaSequence_add da xy hloop N r hrL

end PeriodicRun

/-! ### From DBA and DCA to Saturated FDFAs (Theorem 6, `thm:dba-to-fdfa`, `main.tex:528-545`) -/

section DbaDcaToFDFA

variable {Q Symbol : Type*}

/-- Progress transition for DBA/DCA-to-FDFA: tracks the state of `da` and a Boolean flag
indicating whether a state in `acc` has been visited on a nonempty prefix (`main.tex:535`). -/
private noncomputable def buchiProgressTr (da : DA Q Symbol) (acc : Set Q) :
    (Q × Bool) → Symbol → (Q × Bool) := by
  classical
  exact fun s a =>
    let q' := da.tr s.1 a
    (q', s.2 || decide (q' ∈ acc))

private theorem buchiProgress_mtr (da : DA Q Symbol) (acc : Set Q) (s : Q × Bool)
    (w : List Symbol) :
    let M : FLTS (Q × Bool) Symbol := ⟨buchiProgressTr da acc⟩
    (M.mtr s w).1 = da.mtr s.1 w ∧
      ((M.mtr s w).2 = true ↔
        s.2 = true ∨ ∃ r, 1 ≤ r ∧ r ≤ w.length ∧ da.mtr s.1 (w.take r) ∈ acc) := by
  classical
  induction w generalizing s with
  | nil =>
    intro M
    refine ⟨rfl, ?_⟩
    simp [FLTS.mtr_nil_eq]
  | cons a rest ih =>
    intro M
    have hm : M.mtr s (a :: rest) = M.mtr (buchiProgressTr da acc s a) rest := rfl
    rw [hm]
    obtain ⟨h1, h2⟩ := ih (buchiProgressTr da acc s a)
    have htr1 : (buchiProgressTr da acc s a).1 = da.tr s.1 a := rfl
    rw [htr1] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    have hstep : (buchiProgressTr da acc s a).2 = true ↔ s.2 = true ∨ da.tr s.1 a ∈ acc := by
      simp [buchiProgressTr]
    rw [hstep, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (ha | ⟨r, hr1, hrlen, hrmem⟩)
      · exact ⟨1, le_rfl, by simp, by simpa [FLTS.mtr] using ha⟩
      · exact ⟨r + 1, by omega, by simp; omega,
          by simpa [List.take_succ_cons, FLTS.mtr] using hrmem⟩
    · rintro ⟨r, hr1, hrlen, hrmem⟩
      rcases r with _ | r
      · omega
      · rcases r with _ | r
        · exact Or.inl (by simpa [FLTS.mtr] using hrmem)
        · exact Or.inr ⟨r + 1, by omega, by simp at hrlen; omega,
            by simpa [List.take_succ_cons, FLTS.mtr] using hrmem⟩

/-- Saturated FDFA of size `(n, 2n)` characterizing a deterministic Büchi automaton `D`
(`thm:dba-to-fdfa`, `main.tex:534-535`). -/
noncomputable def dbaToFDFA (D : DA.Buchi Q Symbol) :
    FDFA Q (fun _ => Q × Bool) Symbol where
  leading := D.toDA
  progress q :=
    { tr := buchiProgressTr D.toDA D.accept
      start := (q, false)
      accept := {s | s.2 = true} }

/-- Saturated FDFA of size `(n, 2n)` characterizing a deterministic co-Büchi automaton `D`
(`thm:dba-to-fdfa`, `main.tex:534-535`). -/
noncomputable def dcaToFDFA (D : CoBuchiDA Q Symbol) :
    FDFA Q (fun _ => Q × Bool) Symbol where
  leading := D.toDA
  progress q :=
    { tr := buchiProgressTr D.toDA D.accept
      start := (q, false)
      accept := {s | s.2 = false} }

/-- Size of `dbaToFDFA D` is `(n, 2n)` (`thm:dba-to-fdfa`, `main.tex:529`). -/
theorem size_dbaToFDFA [Fintype Q] (D : DA.Buchi Q Symbol) :
    (dbaToFDFA D).size = (Fintype.card Q, 2 * Fintype.card Q) := by
  rw [FDFA.size_eq]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card Q) 2]
  have hne : (Finset.univ : Finset Q).Nonempty := ⟨D.start, Finset.mem_univ _⟩
  exact Prod.ext rfl (Finset.sup_const hne (2 * Fintype.card Q))

/-- Size of `dcaToFDFA D` is `(n, 2n)` (`thm:dba-to-fdfa`, `main.tex:529`). -/
theorem size_dcaToFDFA [Fintype Q] (D : CoBuchiDA Q Symbol) :
    (dcaToFDFA D).size = (Fintype.card Q, 2 * Fintype.card Q) := by
  rw [FDFA.size_eq]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card Q) 2]
  have hne : (Finset.univ : Finset Q).Nonempty := ⟨D.start, Finset.mem_univ _⟩
  exact Prod.ext rfl (Finset.sup_const hne (2 * Fintype.card Q))

/-- **Theorem 6 (DBA case, `thm:dba-to-fdfa`, `main.tex:528-545`)**:
`dbaToFDFA D` characterizes `⟦D⟧` (and is hence saturated). -/
theorem characterizes_dbaToFDFA [Finite Q] (D : DA.Buchi Q Symbol) :
    Characterizes (dbaToFDFA D).language (ωAcceptor.language D) := by
  rw [characterizes_iff]
  intro p
  set xy := daNormalize D.toDA p
  have hnorm_eq : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence D.toDA p
  have hloop := daNormalize_loop D.toDA p
  rw [FDFA.mem_language, FDFA.accepts_iff, ωAcceptor.mem_language, ← hnorm_eq]
  change ((dbaToFDFA D).progress (D.mtr D.start xy.pre)).mtr
      (D.mtr D.start xy.pre, false) xy.per ∈ {s : Q × Bool | s.2 = true} ↔
    ∃ᶠ k in atTop, D.run xy.toOmegaSequence k ∈ D.accept
  have hmtr := (buchiProgress_mtr D.toDA D.accept (D.mtr D.start xy.pre, false) xy.per).2
  change (((dbaToFDFA D).progress (D.mtr D.start xy.pre)).mtr
      (D.mtr D.start xy.pre, false) xy.per).2 = true ↔ _ at hmtr
  simp only [Set.mem_ofPred_eq]
  rw [hmtr]
  simp only [Bool.false_eq_true, false_or]
  rw [ωSequence.frequently_in_finite_type]
  have hinf := da_infOcc_toOmegaSequence D.toDA xy hloop
  constructor
  · rintro ⟨r, hr1, hrlen, hrmem⟩
    refine ⟨D.mtr (D.mtr D.start xy.pre) (xy.per.take r), hrmem, ?_⟩
    change D.mtr (D.mtr D.start xy.pre) (xy.per.take r) ∈ (D.run xy.toOmegaSequence).infOcc
    rw [hinf]
    exact ⟨r, hr1, hrlen, rfl⟩
  · rintro ⟨s, hsacc, hsinf⟩
    have hs : s ∈ (D.run xy.toOmegaSequence).infOcc := hsinf
    rw [hinf] at hs
    obtain ⟨r, hr1, hrlen, rfl⟩ := hs
    exact ⟨r, hr1, hrlen, hsacc⟩

theorem isSaturated_dbaToFDFA [Finite Q] (D : DA.Buchi Q Symbol) :
    (dbaToFDFA D).IsSaturated :=
  FDFA.isSaturated_of_characterizes (characterizes_dbaToFDFA D)

/-- **Theorem 6 (DCA case, `thm:dba-to-fdfa`, `main.tex:528-545`)**:
`dcaToFDFA D` characterizes `⟦D⟧` (and is hence saturated). -/
theorem characterizes_dcaToFDFA [Finite Q] (D : CoBuchiDA Q Symbol) :
    Characterizes (dcaToFDFA D).language (ωAcceptor.language D) := by
  rw [characterizes_iff]
  intro p
  set xy := daNormalize D.toDA p
  have hnorm_eq : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence D.toDA p
  have hloop := daNormalize_loop D.toDA p
  rw [FDFA.mem_language, FDFA.accepts_iff, ωAcceptor.mem_language, ← hnorm_eq]
  change ((dcaToFDFA D).progress (D.mtr D.start xy.pre)).mtr
      (D.mtr D.start xy.pre, false) xy.per ∈ {s : Q × Bool | s.2 = false} ↔
    ∀ᶠ k in atTop, D.run xy.toOmegaSequence k ∉ D.accept
  have hmtr := (buchiProgress_mtr D.toDA D.accept (D.mtr D.start xy.pre, false) xy.per).2
  change (((dcaToFDFA D).progress (D.mtr D.start xy.pre)).mtr
      (D.mtr D.start xy.pre, false) xy.per).2 = true ↔ _ at hmtr
  simp only [Set.mem_ofPred_eq, Bool.eq_false_iff, ne_eq]
  rw [hmtr]
  simp only [Bool.false_eq_true, false_or]
  rw [← Filter.not_frequently, ωSequence.frequently_in_finite_type]
  have hinf := da_infOcc_toOmegaSequence D.toDA xy hloop
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨r, hr1, hrlen, hrmem⟩
    refine ⟨D.mtr (D.mtr D.start xy.pre) (xy.per.take r), hrmem, ?_⟩
    change D.mtr (D.mtr D.start xy.pre) (xy.per.take r) ∈ (D.run xy.toOmegaSequence).infOcc
    rw [hinf]
    exact ⟨r, hr1, hrlen, rfl⟩
  · rintro ⟨s, hsacc, hsinf⟩
    have hs : s ∈ (D.run xy.toOmegaSequence).infOcc := hsinf
    rw [hinf] at hs
    obtain ⟨r, hr1, hrlen, rfl⟩ := hs
    exact ⟨r, hr1, hrlen, hsacc⟩

theorem isSaturated_dcaToFDFA [Finite Q] (D : CoBuchiDA Q Symbol) :
    (dcaToFDFA D).IsSaturated :=
  FDFA.isSaturated_of_characterizes (characterizes_dcaToFDFA D)

end DbaDcaToFDFA

/-! ### From DPA to Saturated FDFA (Theorem 7, `thm:dpa-to-fdfa`, `main.tex:549-563`) -/

section DpaToFDFA

variable {Q Symbol : Type*}

/-- Color index `κ(q) - 1 : Fin D.colors` of a DPA state `q`. -/
private def dpaColorIdx (D : ParityDA Q Symbol) (q : Q) : Fin D.colors :=
  ⟨D.color q - 1, by have h1 := D.color_pos q; have h2 := D.color_le q; omega⟩

/-- Progress transition for DPA-to-FDFA (`main.tex:558`): tracks state `q` and running minimum
color index in `Fin D.colors`. -/
private def parityProgressTr (D : ParityDA Q Symbol) (s : Q × Fin D.colors) (a : Symbol) :
    Q × Fin D.colors :=
  let q' := D.tr s.1 a
  (q', ⟨min s.2.val (D.color q' - 1), lt_of_le_of_lt (min_le_left _ _) s.2.isLt⟩)

private theorem parityProgress_mtr_snd (D : ParityDA Q Symbol) (s : Q × Fin D.colors)
    (w : List Symbol) :
    let M : FLTS (Q × Fin D.colors) Symbol := ⟨parityProgressTr D⟩
    (M.mtr s w).1 = D.mtr s.1 w ∧
    ((M.mtr s w).2.val + 1 ≤ s.2.val + 1) ∧
    (∀ r, 1 ≤ r → r ≤ w.length → (M.mtr s w).2.val + 1 ≤ D.color (D.mtr s.1 (w.take r))) ∧
    ((M.mtr s w).2.val + 1 = s.2.val + 1 ∨
      ∃ r, 1 ≤ r ∧ r ≤ w.length ∧ (M.mtr s w).2.val + 1 = D.color (D.mtr s.1 (w.take r))) := by
  induction w generalizing s with
  | nil =>
    intro M
    refine ⟨rfl, le_rfl, fun r hr1 hrlen => by simp at hrlen; omega, Or.inl rfl⟩
  | cons a rest ih =>
    intro M
    have hm : M.mtr s (a :: rest) = M.mtr (parityProgressTr D s a) rest := rfl
    rw [hm]
    obtain ⟨h1, hle_step, hle_rest, heq_or⟩ := ih (parityProgressTr D s a)
    have hstep_val : (parityProgressTr D s a).2.val + 1 =
        min (s.2.val + 1) (D.color (D.tr s.1 a)) := by
      simp only [parityProgressTr]
      have hc := D.color_pos (D.tr s.1 a)
      omega
    refine ⟨h1, ?_, ?_, ?_⟩
    · have : (parityProgressTr D s a).2.val + 1 ≤ s.2.val + 1 := by
        rw [hstep_val]; exact min_le_left _ _
      exact le_trans hle_step this
    · intro r hr1 hrlen
      rcases r with _ | r
      · omega
      · rcases r with _ | r
        · have : (parityProgressTr D s a).2.val + 1 ≤ D.color (D.tr s.1 a) := by
            rw [hstep_val]; exact min_le_right _ _
          exact le_trans hle_step this
        · exact hle_rest (r + 1) (by omega) (by simp at hrlen; omega)
    · rcases heq_or with hEq | ⟨r, hr1, hrlen, hEq⟩
      · rw [hEq, hstep_val]
        rcases min_cases (s.2.val + 1) (D.color (D.tr s.1 a)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact Or.inl hmin
        · exact Or.inr ⟨1, le_rfl, by simp, by simpa [FLTS.mtr] using hmin⟩
      · have htr1 : (parityProgressTr D s a).1 = D.tr s.1 a := rfl
        rw [htr1] at hEq
        exact Or.inr ⟨r + 1, by omega, by simp; omega,
          by simpa [List.take_succ_cons, FLTS.mtr] using hEq⟩

/-- Saturated FDFA of size `(n, k * n)` characterizing a deterministic parity automaton `D`
with `n` states and `k` colors (`thm:dpa-to-fdfa`, `main.tex:555-559`). -/
def dpaToFDFA (D : ParityDA Q Symbol) :
    FDFA Q (fun _ => Q × Fin D.colors) Symbol where
  leading := D.toDA
  progress q :=
    { tr := parityProgressTr D
      start := (q, dpaColorIdx D q)
      accept := {s | Odd (s.2.val + 1)} }

/-- Size of `dpaToFDFA D` is `(n, k * n)` (`thm:dpa-to-fdfa`, `main.tex:550`). -/
theorem size_dpaToFDFA [Fintype Q] (D : ParityDA Q Symbol) :
    (dpaToFDFA D).size = (Fintype.card Q, D.colors * Fintype.card Q) := by
  rw [FDFA.size_eq]
  simp only [Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm (Fintype.card Q) D.colors]
  have hne : (Finset.univ : Finset Q).Nonempty := ⟨D.start, Finset.mem_univ _⟩
  exact Prod.ext rfl (Finset.sup_const hne (D.colors * Fintype.card Q))

/-- **Theorem 7 (`thm:dpa-to-fdfa`, `main.tex:549-563`)**:
`dpaToFDFA D` characterizes `⟦D⟧` (and is hence saturated). -/
theorem characterizes_dpaToFDFA [Finite Q] (D : ParityDA Q Symbol) :
    Characterizes (dpaToFDFA D).language (ωAcceptor.language D) := by
  rw [characterizes_iff]
  intro p
  set xy := daNormalize D.toDA p
  have hnorm_eq : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence D.toDA p
  have hloop := daNormalize_loop D.toDA p
  set q := D.mtr D.start xy.pre
  have hq_loop : D.mtr q xy.per = q := daNormalize_mtr_per D.toDA p
  rw [FDFA.mem_language, FDFA.accepts_iff, ωAcceptor.mem_language, ← hnorm_eq,
    ParityDA.accepts_iff_infOcc]
  have hinf := da_infOcc_toOmegaSequence D.toDA xy hloop
  set res := ((dpaToFDFA D).progress q).mtr (q, dpaColorIdx D q) xy.per
  obtain ⟨_, hle0, hle_all, heq_or⟩ := parityProgress_mtr_snd D (q, dpaColorIdx D q) xy.per
  have hstart_val : (dpaColorIdx D q).val + 1 = D.color q := by
    simp only [dpaColorIdx]
    have := D.color_pos q
    omega
  set c := res.2.val + 1
  -- Show `c` is the exact minimum color appearing in `(D.run xy.toOmegaSequence).infOcc`
  have hc_in : ∃ s ∈ (D.run xy.toOmegaSequence).infOcc, D.color s = c := by
    rcases heq_or with hEq | ⟨r, hr1, hrlen, hEq⟩
    · refine ⟨q, ?_, (hEq.trans hstart_val).symm⟩
      rw [hinf]
      exact ⟨xy.per.length, xy.per_length_pos, le_rfl, by simpa using hq_loop.symm⟩
    · refine ⟨D.mtr q (xy.per.take r), ?_, hEq.symm⟩
      rw [hinf]
      exact ⟨r, hr1, hrlen, rfl⟩
  have hc_min : ∀ s ∈ (D.run xy.toOmegaSequence).infOcc, c ≤ D.color s := by
    intro s hs
    rw [hinf] at hs
    obtain ⟨r, hr1, hrlen, rfl⟩ := hs
    exact hle_all r hr1 hrlen
  change Odd c ↔
    ∃ c', Odd c' ∧ (∃ s ∈ (D.run xy.toOmegaSequence).infOcc, D.color s = c') ∧
      ∀ c'' < c', ∀ s ∈ (D.run xy.toOmegaSequence).infOcc, D.color s ≠ c''
  constructor
  · intro hodd
    refine ⟨c, hodd, hc_in, fun c'' hc'' s hs heq => ?_⟩
    have := hc_min s hs
    omega
  · rintro ⟨c', hodd', ⟨s', hs', hcs'⟩, hmin'⟩
    have hc_le : c ≤ c' := hcs' ▸ hc_min s' hs'
    have hc'_le : c' ≤ c := by
      by_contra hlt
      obtain ⟨s, hs, hcs⟩ := hc_in
      exact hmin' c (by omega) s hs hcs
    have : c = c' := le_antisymm hc_le hc'_le
    rwa [this]

theorem isSaturated_dpaToFDFA [Finite Q] (D : ParityDA Q Symbol) :
    (dpaToFDFA D).IsSaturated :=
  FDFA.isSaturated_of_characterizes (characterizes_dpaToFDFA D)

end DpaToFDFA

/-! ### Calbrix–Nivat–Podelski Lemma (Lemma 2, `lem:MN`, `main.tex:596-598`) -/

section CalbrixNivatPodelski

variable {Symbol : Type*}

private theorem mem_kstar_of_extract_range {N : Language Symbol} {w : ωSequence Symbol}
    {f : ℕ → ℕ} (hf : StrictMono f) (hN : ∀ m, w.extract (f m) (f (m + 1)) ∈ N)
    {a b : ℕ} (hab : a ≤ b) :
    w.extract (f a) (f b) ∈ N∗ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    exact ⟨[], by simp, fun _ h => nomatch h⟩
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨[], by simp, fun _ h => nomatch h⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hsplit : w.extract (f a) (f (b + 1)) =
          w.extract (f a) (f b) ++ w.extract (f b) (f (b + 1)) :=
        (ωSequence.append_extract_extract (hf.monotone hab') (hf.monotone (Nat.le_succ b))).symm
      obtain ⟨L, hL1, hL2⟩ := ih hab'
      refine ⟨L ++ [w.extract (f b) (f (b + 1))], ?_, ?_⟩
      · simp [hsplit, hL1]
      · intro y hy
        rcases List.mem_append.mp hy with hyL | hyS
        · exact hL2 y hyL
        · rw [List.mem_singleton.mp hyS]
          exact hN b

private theorem mem_mul_kstar_of_extract_lt {N : Language Symbol} {w : ωSequence Symbol}
    {f : ℕ → ℕ} (hf : StrictMono f) (hN : ∀ m, w.extract (f m) (f (m + 1)) ∈ N)
    {a b : ℕ} (hab : a < b) :
    w.extract (f a) (f b) ∈ N * N∗ := by
  have hsplit : w.extract (f a) (f b) =
      w.extract (f a) (f (a + 1)) ++ w.extract (f (a + 1)) (f b) :=
    (ωSequence.append_extract_extract (hf.monotone (Nat.le_succ a))
      (hf.monotone (Nat.succ_le_of_lt hab))).symm
  rw [hsplit]
  exact Language.mem_mul.mpr
    ⟨_, hN a, _, mem_kstar_of_extract_range hf hN (Nat.succ_le_of_lt hab), rfl⟩

/-- **Lemma 2 (`lem:MN`, Calbrix–Nivat–Podelski, `main.tex:596-598`)**:
let `M, N ⊆ Σ*` satisfy `M * N∗ = M` and `N * N∗ = N` (i.e., `N⁺ = N`). Then for every
ultimately periodic word `w = u₀ v₀^ω`, we have `w ∈ M * N^ω` iff there exist `u ∈ M` and
nonempty `v ∈ N` such that `u v^ω = w`. -/
theorem mem_hmul_omegaPow_iff_of_ultimatelyPeriodic [Inhabited Symbol]
    {M N : Language Symbol} (hMN : M * N∗ = M) (hN : N * N∗ = N) (p : UpPair Symbol) :
    p.toOmegaSequence ∈ M * N^ω ↔
      ∃ u ∈ M, ∃ v ∈ N, ∃ hv : v ≠ [], (UpPair.mk u v hv).toOmegaSequence = p.toOmegaSequence := by
  set w := p.toOmegaSequence
  constructor
  · intro hw
    rw [ωLanguage.hmul_seq_prop] at hw
    change ∃ k, w.take k ∈ M ∧ w.drop k ∈ N^ω at hw
    obtain ⟨k, hkM, hdrop⟩ := hw
    rw [ωLanguage.omegaPow_seq_prop] at hdrop
    change ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
      ∀ m, (w.drop k).extract (f m) (f (m + 1)) ∈ N at hdrop
    obtain ⟨f, hf_mono, hf0, hfN⟩ := hdrop
    -- Define shifted positions `g m = k + f m`
    let g : ℕ → ℕ := fun m => k + f m
    have hg_mono : StrictMono g := fun a b hab => Nat.add_lt_add_left (hf_mono hab) k
    have hgN : ∀ m, w.extract (g m) (g (m + 1)) ∈ N := fun m => by
      simpa [g, ωSequence.extract_drop] using hfN m
    -- Since `g` is strictly monotone, `g m ≥ m`, so for `m ≥ p.pre.length`, `g m ≥ p.pre.length`
    set L := p.per.length
    have hLpos : 0 < L := p.per_length_pos
    let base := p.pre.length
    have hge_base : ∀ m, base ≤ g (base + m) := fun m => by
      have : base + m ≤ f (base + m) := hf_mono.id_le (base + m)
      simp only [g]; omega
    -- Pigeonhole on `(g (base + j) - base) % L` for `j : Fin (L + 1)`
    have hcard : Fintype.card (Fin L) < Fintype.card (Fin (L + 1)) := by simp
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (L + 1) =>
        (⟨(g (base + j.val) - base) % L, Nat.mod_lt _ hLpos⟩ : Fin L)) hcard
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hne.symm hab.symm (by
        have : a.val ≠ b.val := fun h => hne (Fin.ext h)
        omega)
    set idx1 := base + a.val
    set idx2 := base + b.val
    have hidx_lt : idx1 < idx2 := by omega
    have hg_lt : g idx1 < g idx2 := hg_mono hidx_lt
    have hg1_ge : base ≤ g idx1 := hge_base a.val
    have hmod_eq : (g idx1 - base) % L = (g idx2 - base) % L := congrArg Fin.val hab
    set u := w.extract 0 (g idx1)
    set v := w.extract (g idx1) (g idx2)
    have hv_ne : v ≠ [] := by
      intro h
      rw [ωSequence.extract_eq_nil_iff] at h
      omega
    have huM : u ∈ M := by
      have hsplit : u = w.take k ++ w.extract (g 0) (g idx1) := by
        have hg0 : g 0 = k := by simp [g, hf0]
        rw [hg0, ← ωSequence.extract_eq_take]
        exact (ωSequence.append_extract_extract (Nat.zero_le k) (by simp [g])).symm
      rw [hsplit, ← hMN]
      exact Language.mem_mul.mpr
        ⟨_, hkM, _, mem_kstar_of_extract_range hg_mono hgN (Nat.zero_le _), rfl⟩
    have hvN : v ∈ N := by
      rw [← hN]
      exact mem_mul_kstar_of_extract_lt hg_mono hgN hidx_lt
    refine ⟨u, huM, v, hvN, hv_ne, ?_⟩
    -- Prove `(u, v).toOmegaSequence = w` since `L ∣ (g idx2 - g idx1)` and `g idx1 ≥ base`
    have hdvd : L ∣ (g idx2 - g idx1) := by
      have h1 := Nat.div_add_mod (g idx1 - base) L
      have h2 := Nat.div_add_mod (g idx2 - base) L
      have hsub : g idx2 - g idx1 = (g idx2 - base) - (g idx1 - base) := by omega
      refine ⟨(g idx2 - base) / L - (g idx1 - base) / L, ?_⟩
      have hdiv_le : (g idx1 - base) / L ≤ (g idx2 - base) / L :=
        Nat.div_le_div_right (by omega)
      rw [Nat.mul_sub_left_distrib]
      omega
    obtain ⟨c, hc⟩ := hdvd
    ext n
    have hulen : u.length = g idx1 := by simp [u]
    have hvlen : v.length = g idx2 - g idx1 := by simp [v]
    by_cases hn : n < g idx1
    · rw [UpPair.toOmegaSequence_lt _ (by rwa [hulen])]
      simpa [u] using ωSequence.get_extract (xs := w) (m := 0) (n := g idx1) (k := n) (by omega)
    · have hge : g idx1 ≤ n := Nat.le_of_not_lt hn
      rw [UpPair.toOmegaSequence_ge _ (by rwa [hulen])]
      have hrmod : (n - u.length) % v.length < g idx2 - g idx1 := by
        rw [hvlen]; exact Nat.mod_lt _ (by omega)
      have hget : v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv_ne)) =
          w (g idx1 + (n - g idx1) % (g idx2 - g idx1)) := by
        simpa [v, hulen, hvlen] using ωSequence.get_extract (xs := w) (m := g idx1) (n := g idx2)
          (k := (n - u.length) % v.length) hrmod
      rw [hget]
      set q := (n - g idx1) / (g idx2 - g idx1)
      have hdiv : (g idx2 - g idx1) * q + (n - g idx1) % (g idx2 - g idx1) = n - g idx1 :=
        Nat.div_add_mod (n - g idx1) (g idx2 - g idx1)
      have hn_eq : n = (g idx1 + (n - g idx1) % (g idx2 - g idx1)) + (q * c) * L := by
        have hmul : (g idx2 - g idx1) * q = (q * c) * L := by
          rw [hc]; ring
        omega
      conv_rhs => rw [hn_eq]
      exact (p.toOmegaSequence_periodic
        (k := g idx1 + (n - g idx1) % (g idx2 - g idx1)) (by omega) (q * c)).symm
  · rintro ⟨u, huM, v, hvN, hv_ne, heq⟩
    rw [← heq, ωLanguage.hmul_seq_prop]
    change ∃ k, (UpPair.mk u v hv_ne).toOmegaSequence.take k ∈ M ∧
      (UpPair.mk u v hv_ne).toOmegaSequence.drop k ∈ N^ω
    refine ⟨u.length, ?_, ?_⟩
    · rw [← ωSequence.extract_eq_take, UpPair.extract_toOmegaSequence_prefix]
      exact huM
    · rw [ωLanguage.omegaPow_seq_prop]
      change ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
        ∀ m, ((UpPair.mk u v hv_ne).toOmegaSequence.drop u.length).extract (f m) (f (m + 1)) ∈ N
      refine ⟨fun m => m * v.length, ?_, by simp, fun m => ?_⟩
      · intro a b hab
        exact Nat.mul_lt_mul_of_pos_right hab (List.length_pos_iff.mpr hv_ne)
      · rw [ωSequence.extract_drop]
        simpa using (UpPair.extract_toOmegaSequence_period ⟨u, v, hv_ne⟩ m).symm ▸ hvN

end CalbrixNivatPodelski

/-! ### From Saturated FDFA to NBA (Theorem 9, `thm:fdfa-to-nba`, `main.tex:602-631`) -/

section FdfaToNBA

variable {Q Symbol : Type*} {P : Q → Type*}

/-- Component state space for the `(q, f)`-branch of the $\epsilon$-free NBA construction
(`main.tex:620`): `Q` (for `M_q`), `Unit` (the unique accepting reset state), and
`Q × P q × P q` (for the interior of nonempty words in `N_{q,f}`). -/
abbrev FDFABranchState (Q : Type*) (Pq : Type*) := Q ⊕ Unit ⊕ (Q × Pq × Pq)

/-- Branch index `(q, f)` with `q : Q` and `f ∈ (F.progress q).accept`. -/
abbrev FDFABranchIdx (F : FDFA Q P Symbol) :=
  Σ q : Q, {f : P q // f ∈ (F.progress q).accept}

/-- Total state space of the $\epsilon$-free NBA `fdfaToNBA F` (`main.tex:620`). -/
abbrev FDFAToNBAState (F : FDFA Q P Symbol) :=
  Σ i : FDFABranchIdx F, FDFABranchState Q (P i.1)

/-- The language `M_q = {u ∈ Σ* | Q(u) = q}` (`main.tex:612`). -/
def langM (F : FDFA Q P Symbol) (q : Q) : Language Symbol :=
  {u | F.leading.mtr F.leading.start u = q}

/-- The language `N_{q,f} = {v ∈ Σ* | δ(q, v) = q ∧ P_q(v) = f ∧ δ_q(f, v) = f}`
(`main.tex:613`). -/
def langN (F : FDFA Q P Symbol) (q : Q) (f : P q) : Language Symbol :=
  {v | F.leading.mtr q v = q ∧ (F.progress q).mtr (F.progress q).start v = f ∧
    (F.progress q).mtr f v = f}

private theorem langM_mul_kstar_langN (F : FDFA Q P Symbol) (q : Q) (f : P q) :
    langM F q * (langN F q f)∗ = langM F q := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, z, hz, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hz
    have hfix : F.leading.mtr q L.flatten = q := by
      clear hw hz
      induction L with
      | nil => simp [FLTS.mtr_nil_eq]
      | cons v rest ih =>
        rw [List.flatten_cons, FLTS.mtr_append_eq,
          (hL v List.mem_cons_self).1, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    change F.leading.mtr F.leading.start (u ++ L.flatten) = q
    rw [FLTS.mtr_append_eq, hu, hfix]
  · intro hu
    exact Language.mem_mul.mpr
      ⟨w, hu, [], Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, List.append_nil w⟩

private theorem langN_mul_kstar_langN (F : FDFA Q P Symbol) (q : Q) (f : P q) :
    langN F q f * (langN F q f)∗ = langN F q f := by
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, z, hz, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hz
    have hfix : F.leading.mtr q L.flatten = q ∧ (F.progress q).mtr f L.flatten = f := by
      clear hw hz
      induction L with
      | nil => simp [FLTS.mtr_nil_eq]
      | cons x rest ih =>
        obtain ⟨hx1, _, hx3⟩ := hL x List.mem_cons_self
        obtain ⟨ih1, ih2⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        exact ⟨by rw [List.flatten_cons, FLTS.mtr_append_eq, hx1, ih1],
          by rw [List.flatten_cons, FLTS.mtr_append_eq, hx3, ih2]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [FLTS.mtr_append_eq, hv.1, hfix.1]
    · rw [FLTS.mtr_append_eq, hv.2.1, hfix.2]
    · rw [FLTS.mtr_append_eq, hv.2.2, hfix.2]
  · intro hv
    exact Language.mem_mul.mpr
      ⟨w, hv, [], Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, List.append_nil w⟩

/-- Product transition on `Q × P q × P q` for tracking `N_{q,f}`. -/
private def prodNTr (F : FDFA Q P Symbol) (q : Q) (s : Q × P q × P q) (a : Symbol) :
    Q × P q × P q :=
  (F.leading.tr s.1 a, (F.progress q).tr s.2.1 a, (F.progress q).tr s.2.2 a)

private theorem prodN_mtr (F : FDFA Q P Symbol) (q : Q) (s : Q × P q × P q) (w : List Symbol) :
    (⟨prodNTr F q⟩ : FLTS (Q × P q × P q) Symbol).mtr s w =
      (F.leading.mtr s.1 w, (F.progress q).mtr s.2.1 w, (F.progress q).mtr s.2.2 w) := by
  induction w generalizing s with
  | nil => simp [FLTS.mtr_nil_eq]
  | cons a rest ih => exact ih (prodNTr F q s a)

/-- Branch transition relation for recognizing `M_q · N_{q,f}^ω` without $\epsilon$-transitions. -/
private def branchTr (F : FDFA Q P Symbol) (q : Q) (f : P q) :
    FDFABranchState Q (P q) → Symbol → FDFABranchState Q (P q) → Prop
  | Sum.inl r, a, Sum.inl r' => r' = F.leading.tr r a
  | Sum.inl r, a, Sum.inr (Sum.inl ()) => F.leading.tr r a = q
  | Sum.inr (Sum.inl ()), a, Sum.inr (Sum.inr s') =>
      s' = prodNTr F q (q, (F.progress q).start, f) a
  | Sum.inr (Sum.inl ()), a, Sum.inr (Sum.inl ()) =>
      prodNTr F q (q, (F.progress q).start, f) a = (q, f, f)
  | Sum.inr (Sum.inr s), a, Sum.inr (Sum.inr s') => s' = prodNTr F q s a
  | Sum.inr (Sum.inr s), a, Sum.inr (Sum.inl ()) => prodNTr F q s a = (q, f, f)
  | _, _, _ => False

/-- Single-branch $\epsilon$-free NBA recognizing `M_q · N_{q,f}^ω`. -/
def fdfaBranchNBA (F : FDFA Q P Symbol) (q : Q) (f : P q) :
    NA.Buchi (FDFABranchState Q (P q)) Symbol where
  Tr := branchTr F q f
  start := {s | s = Sum.inl F.leading.start ∨ (F.leading.start = q ∧ s = Sum.inr (Sum.inl ()))}
  accept := {Sum.inr (Sum.inl ())}

private theorem branch_prefix_reach (F : FDFA Q P Symbol) (q : Q) (f : P q)
    {w : ωSequence Symbol} {ss : ωSequence (FDFABranchState Q (P q))}
    (hrun : (fdfaBranchNBA F q f).Run w ss) {t₀ : ℕ}
    (ht₀ : ss t₀ = Sum.inr (Sum.inl ()))
    (hfirst : ∀ j < t₀, ss j ≠ Sum.inr (Sum.inl ())) :
    w.extract 0 t₀ ∈ langM F q := by
  rcases t₀ with _ | t₀
  · have hstart := hrun.start
    simp only [fdfaBranchNBA, Set.mem_ofPred_eq, ht₀] at hstart
    rcases hstart with h | ⟨hq, _⟩
    · exact nomatch h
    · change F.leading.mtr F.leading.start [] = q
      simpa [FLTS.mtr_nil_eq] using hq
  · -- Before `t₀ + 1`, `ss` stays in `Sum.inl` tracking `F.leading.run`
    have hinl : ∀ j ≤ t₀, ss j = Sum.inl (F.leading.run w j) := by
      intro j hj
      induction j with
      | zero =>
        have hstart := hrun.start
        simp only [fdfaBranchNBA, Set.mem_ofPred_eq] at hstart
        rcases hstart with h | ⟨_, h⟩
        · exact h
        · exact absurd h (hfirst 0 (by omega))
      | succ j ih =>
        have htr := hrun.trans j
        rw [ih (by omega)] at htr
        have hne : ss (j + 1) ≠ Sum.inr (Sum.inl ()) := hfirst (j + 1) (by omega)
        cases hss : ss (j + 1) with
        | inl r =>
          rw [hss] at htr
          simp only [fdfaBranchNBA, branchTr] at htr
          rw [htr, DA.run_succ]
        | inr y =>
          cases y with
          | inl u => exact absurd hss hne
          | inr _ =>
            rw [hss] at htr
            exact False.elim htr
    have htr_last := hrun.trans t₀
    rw [hinl t₀ le_rfl, ht₀] at htr_last
    simp only [fdfaBranchNBA, branchTr] at htr_last
    change F.leading.mtr F.leading.start (w.extract 0 (t₀ + 1)) = q
    rw [DA.mtr_extract_eq_run, DA.run_succ]
    exact htr_last

private theorem branch_segment_mem_langN (F : FDFA Q P Symbol) (q : Q) (f : P q)
    {w : ωSequence Symbol} {ss : ωSequence (FDFABranchState Q (P q))}
    (hrun : (fdfaBranchNBA F q f).Run w ss) {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (ht₁ : ss t₁ = Sum.inr (Sum.inl ()))
    (ht₂ : ss t₂ = Sum.inr (Sum.inl ()))
    (hmid : ∀ j, t₁ < j → j < t₂ → ss j ≠ Sum.inr (Sum.inl ())) :
    w.extract t₁ t₂ ∈ langN F q f := by
  let M : FLTS (Q × P q × P q) Symbol := ⟨prodNTr F q⟩
  set s₀ : Q × P q × P q := (q, (F.progress q).start, f)
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
  · -- Single step `t₂ = t₁ + 1`
    have heq' : t₁ + 1 = t₂ := heq
    have htr := hrun.trans t₁
    rw [ht₁, heq', ht₂] at htr
    simp only [fdfaBranchNBA, branchTr] at htr
    have hextr : w.extract t₁ (t₁ + 1) = [w t₁] := by
      simpa using ωSequence.extract_succ_right (xs := w) (m := t₁) (n := t₁) le_rfl
    rw [← heq', hextr]
    have h1 := congrArg Prod.fst htr
    have h2 := congrArg (fun x => x.2.1) htr
    have h3 := congrArg (fun x => x.2.2) htr
    exact ⟨h1, h2, h3⟩
  · -- Multi-step `t₁ + 1 < t₂`
    have htrack : ∀ d, 1 ≤ d → t₁ + d < t₂ →
        ss (t₁ + d) = Sum.inr (Sum.inr (M.mtr s₀ (w.extract t₁ (t₁ + d)))) := by
      intro d hd1 hdt
      induction d with
      | zero => omega
      | succ d ih =>
        rcases d with _ | d
        · have htr := hrun.trans t₁
          rw [ht₁] at htr
          have hne := hmid (t₁ + 1) (by omega) hdt
          cases hss : ss (t₁ + 1) with
          | inl _ => rw [hss] at htr; exact False.elim htr
          | inr y =>
            cases y with
            | inl _ => exact absurd hss hne
            | inr s' =>
              rw [hss] at htr
              simp only [fdfaBranchNBA, branchTr] at htr
              have hextr : w.extract t₁ (t₁ + 1) = [w t₁] := by
                simpa using ωSequence.extract_succ_right (xs := w) (m := t₁) (n := t₁) le_rfl
              rw [hextr, htr]
              rfl
        · have hprev := ih (by omega) (by omega)
          have htr := hrun.trans (t₁ + (d + 1))
          rw [hprev] at htr
          have hne := hmid (t₁ + (d + 1) + 1) (by omega) (by omega)
          cases hss : ss (t₁ + (d + 1) + 1) with
          | inl _ => rw [hss] at htr; exact False.elim htr
          | inr y =>
            cases y with
            | inl _ => exact absurd hss hne
            | inr s' =>
              rw [hss] at htr
              simp only [fdfaBranchNBA, branchTr] at htr
              have hextr : w.extract t₁ (t₁ + (d + 1) + 1) =
                  w.extract t₁ (t₁ + (d + 1)) ++ [w (t₁ + (d + 1))] :=
                ωSequence.extract_succ_right (by omega)
              rw [show t₁ + (d + 2) = t₁ + (d + 1) + 1 by omega, hextr, FLTS.mtr_concat_eq]
              exact congrArg (fun x => Sum.inr (Sum.inr x)) htr
    have hpre_last := htrack (t₂ - t₁ - 1) (by omega) (by omega)
    have htr_last := hrun.trans (t₂ - 1)
    have hidx : t₁ + (t₂ - t₁ - 1) = t₂ - 1 := by omega
    rw [hidx] at hpre_last
    rw [hpre_last, show t₂ - 1 + 1 = t₂ by omega, ht₂] at htr_last
    simp only [fdfaBranchNBA, branchTr] at htr_last
    have hextr : w.extract t₁ t₂ = w.extract t₁ (t₂ - 1) ++ [w (t₂ - 1)] := by
      have := ωSequence.extract_succ_right (xs := w) (m := t₁) (n := t₂ - 1) (by omega)
      rwa [show t₂ - 1 + 1 = t₂ by omega] at this
    have hfinal : M.mtr s₀ (w.extract t₁ t₂) = (q, f, f) := by
      rw [hextr, FLTS.mtr_concat_eq]
      exact htr_last
    rw [prodN_mtr] at hfinal
    exact ⟨congrArg Prod.fst hfinal, congrArg (fun x => x.2.1) hfinal,
      congrArg (fun x => x.2.2) hfinal⟩

/-- Exact language of `fdfaBranchNBA F q f`: `M_q · N_{q,f}^ω` (`main.tex:616-620`). -/
theorem language_fdfaBranchNBA [Inhabited Symbol] (F : FDFA Q P Symbol) (q : Q) (f : P q) :
    ωAcceptor.language (fdfaBranchNBA F q f) = langM F q * (langN F q f)^ω := by
  classical
  apply ωLanguage.mem_ext
  intro w
  rw [ωAcceptor.mem_language, ωLanguage.hmul_seq_prop]
  change (∃ ss, (fdfaBranchNBA F q f).Run w ss ∧
      ∃ᶠ k in atTop, ss k ∈ ({Sum.inr (Sum.inl ())} : Set _)) ↔
    ∃ k, w.take k ∈ langM F q ∧ w.drop k ∈ (langN F q f)^ω
  constructor
  · rintro ⟨ss, hrun, hfreq⟩
    -- Enumerate ALL times `k` where `ss k = Sum.inr (Sum.inl ())` in strictly increasing order!
    set S : Set ℕ := {k | ss k = Sum.inr (Sum.inl ())}
    have hSinf : S.Infinite := by
      rw [← Nat.frequently_atTop_iff_infinite]
      exact hfreq.mono fun _ hk => hk
    obtain ⟨φ, hφ_mono, hφ_range⟩ := ωSequence.strictMono_of_infinite hSinf
    have hφ_mem : ∀ m, ss (φ m) = Sum.inr (Sum.inl ()) := fun m => by
      have : φ m ∈ S := hφ_range ▸ Set.mem_range_self m
      exact this
    have hφ_gap : ∀ m j, φ m < j → j < φ (m + 1) → ss j ≠ Sum.inr (Sum.inl ()) := by
      intro m j h1 h2 hj
      have hjS : j ∈ S := hj
      rw [← hφ_range] at hjS
      obtain ⟨r, rfl⟩ := hjS
      have hmr : m < r := hφ_mono.lt_iff_lt.mp h1
      have hrm : r < m + 1 := hφ_mono.lt_iff_lt.mp h2
      omega
    have hφ_first : ∀ j < φ 0, ss j ≠ Sum.inr (Sum.inl ()) := by
      intro j hj hss
      have hjS : j ∈ S := hss
      rw [← hφ_range] at hjS
      obtain ⟨r, rfl⟩ := hjS
      have : r < 0 := hφ_mono.lt_iff_lt.mp hj
      omega
    refine ⟨φ 0, ?_, ?_⟩
    · rw [← ωSequence.extract_eq_take]
      exact branch_prefix_reach F q f hrun (hφ_mem 0) hφ_first
    · rw [ωLanguage.omegaPow_seq_prop]
      refine ⟨fun m => φ m - φ 0, ?_, by simp, fun m => ?_⟩
      · intro a b hab
        dsimp only
        have hlt := hφ_mono hab
        have h0a := hφ_mono.monotone (Nat.zero_le a)
        omega
      · rw [ωSequence.extract_drop,
          Nat.add_sub_cancel' (hφ_mono.monotone (Nat.zero_le m)),
          Nat.add_sub_cancel' (hφ_mono.monotone (Nat.zero_le (m + 1)))]
        exact branch_segment_mem_langN F q f hrun (hφ_mono (Nat.lt_succ_self m))
          (hφ_mem m) (hφ_mem (m + 1)) (hφ_gap m)
  · rintro ⟨k, hkM, hdrop⟩
    rw [ωLanguage.omegaPow_seq_prop] at hdrop
    obtain ⟨g, hg_mono, hg0, hgN⟩ := hdrop
    let φ : ℕ → ℕ := fun m => k + g m
    have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_left (hg_mono hab) k
    have hφ0 : φ 0 = k := by simp [φ, hg0]
    have hφN : ∀ m, w.extract (φ m) (φ (m + 1)) ∈ langN F q f := fun m => by
      simpa [φ, ωSequence.extract_drop] using hgN m
    have hseg_eq : ∀ {t m}, φ m ≤ t → t < φ (m + 1) → Nat.segment φ t = m := by
      intro t m h1 h2
      have hge0 : φ 0 ≤ t := le_trans (hφ_mono.monotone (Nat.zero_le m)) h1
      have hlb := Nat.segment_lower_bound' hφ_mono hge0
      have hub := Nat.segment_upper_bound' hφ_mono hge0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : φ (Nat.segment φ t + 1) ≤ φ m := hφ_mono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · have : φ (m + 1) ≤ φ (Nat.segment φ t) := hφ_mono.monotone (Nat.succ_le_of_lt hgt)
        omega
    let M : FLTS (Q × P q × P q) Symbol := ⟨prodNTr F q⟩
    set s₀ : Q × P q × P q := (q, (F.progress q).start, f)
    let ss : ωSequence (FDFABranchState Q (P q)) :=
      ⟨fun t =>
        if t < k then
          Sum.inl (F.leading.run w t)
        else
          let m := Nat.segment φ t
          if t = φ m then Sum.inr (Sum.inl ())
          else Sum.inr (Sum.inr (M.mtr s₀ (w.extract (φ m) t)))⟩
    have hss_at_φ : ∀ m, ss (φ m) = Sum.inr (Sum.inl ()) := fun m => by
      have hge : ¬(φ m < k) := by
        have := hφ_mono.monotone (Nat.zero_le m)
        omega
      have hseg : Nat.segment φ (φ m) = m :=
        hseg_eq le_rfl (hφ_mono (Nat.lt_succ_self m))
      change (if φ m < k then _ else _) = _
      simp only [hge, ↓reduceIte, hseg]
    refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
    · -- Start state
      change ss 0 ∈ (fdfaBranchNBA F q f).start
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h0 : ss 0 = Sum.inr (Sum.inl ()) := by simpa [hφ0] using hss_at_φ 0
        rw [h0]
        refine Or.inr ⟨?_, rfl⟩
        change F.leading.mtr F.leading.start (w.take 0) = q at hkM
        simpa [ωSequence.take, FLTS.mtr_nil_eq] using hkM
      · change (if 0 < k then _ else _) ∈ _
        simp only [hkpos, ↓reduceIte]
        exact Or.inl rfl
    · -- Valid transitions at every step `t`
      intro t
      by_cases ht : t < k
      · have hst : ss t = Sum.inl (F.leading.run w t) := by
          change (if t < k then _ else _) = _; simp only [ht, ↓reduceIte]
        by_cases ht1 : t + 1 < k
        · have hst1 : ss (t + 1) = Sum.inl (F.leading.run w (t + 1)) := by
            change (if t + 1 < k then _ else _) = _; simp only [ht1, ↓reduceIte]
          rw [hst, hst1]
          exact rfl
        · have htk : t + 1 = k := by omega
          have hst1 : ss (t + 1) = Sum.inr (Sum.inl ()) := by
            rw [htk, ← hφ0]; exact hss_at_φ 0
          rw [hst, hst1]
          simp only [fdfaBranchNBA, branchTr]
          rw [← DA.run_succ, ← DA.mtr_extract_eq_run, htk, ωSequence.extract_eq_take]
          exact hkM
      · have hge : k ≤ t := Nat.le_of_not_lt ht
        have hge0 : φ 0 ≤ t := hφ0 ▸ hge
        set m := Nat.segment φ t
        have hlb : φ m ≤ t := Nat.segment_lower_bound' hφ_mono hge0
        have hub : t < φ (m + 1) := Nat.segment_upper_bound' hφ_mono hge0
        have hge1 : ¬(t + 1 < k) := by omega
        by_cases htm : t = φ m
        · have hst : ss t = Sum.inr (Sum.inl ()) := htm ▸ hss_at_φ m
          by_cases hnext : t + 1 = φ (m + 1)
          · have hst1 : ss (t + 1) = Sum.inr (Sum.inl ()) := hnext ▸ hss_at_φ (m + 1)
            rw [hst, hst1]
            simp only [fdfaBranchNBA, branchTr]
            have hmem := hφN m
            have hextr : w.extract (φ m) (φ (m + 1)) = [w t] := by
              rw [← htm, ← hnext]
              simpa using ωSequence.extract_succ_right (xs := w) (m := t) (n := t) le_rfl
            rw [hextr] at hmem
            exact Prod.ext hmem.1 (Prod.ext hmem.2.1 hmem.2.2)
          · have hseg1 : Nat.segment φ (t + 1) = m := hseg_eq (by omega) (by omega)
            have hne1 : ¬(t + 1 = φ m) := by omega
            have hst1 : ss (t + 1) = Sum.inr (Sum.inr (M.mtr s₀ (w.extract (φ m) (t + 1)))) := by
              change (if t + 1 < k then _ else _) = _
              simp only [hge1, ↓reduceIte, hseg1, hne1]
            rw [hst, hst1]
            simp only [fdfaBranchNBA, branchTr]
            have hextr : w.extract (φ m) (t + 1) = [w t] := by
              rw [← htm]
              simpa using ωSequence.extract_succ_right (xs := w) (m := t) (n := t) le_rfl
            rw [hextr]
            rfl
        · have hst : ss t = Sum.inr (Sum.inr (M.mtr s₀ (w.extract (φ m) t))) := by
            change (if t < k then _ else _) = _
            simp only [ht, ↓reduceIte, show Nat.segment φ t = m from rfl, htm]
          by_cases hnext : t + 1 = φ (m + 1)
          · have hst1 : ss (t + 1) = Sum.inr (Sum.inl ()) := hnext ▸ hss_at_φ (m + 1)
            rw [hst, hst1]
            simp only [fdfaBranchNBA, branchTr]
            have hmem := hφN m
            have hextr : w.extract (φ m) (φ (m + 1)) = w.extract (φ m) t ++ [w t] := by
              rw [← hnext]; exact ωSequence.extract_succ_right hlb
            have hmtr : M.mtr s₀ (w.extract (φ m) (φ (m + 1))) = (q, f, f) := by
              rw [prodN_mtr]
              exact Prod.ext hmem.1 (Prod.ext hmem.2.1 hmem.2.2)
            rw [hextr, FLTS.mtr_concat_eq] at hmtr
            exact hmtr
          · have hseg1 : Nat.segment φ (t + 1) = m := hseg_eq (by omega) (by omega)
            have hne1 : ¬(t + 1 = φ m) := by omega
            have hst1 : ss (t + 1) = Sum.inr (Sum.inr (M.mtr s₀ (w.extract (φ m) (t + 1)))) := by
              change (if t + 1 < k then _ else _) = _
              simp only [hge1, ↓reduceIte, hseg1, hne1]
            rw [hst, hst1]
            simp only [fdfaBranchNBA, branchTr]
            rw [ωSequence.extract_succ_right hlb, FLTS.mtr_concat_eq]
    · -- Visits `Sum.inr (Sum.inl ())` infinitely often (at every `φ m`)
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨φ N, hφ_mono.id_le N, hss_at_φ N⟩

/-- The $\epsilon$-free NBA `B` of size `O(n^2 k^3)` recognizing
`⋃_{q ∈ Q, f ∈ F_q} M_q · N_{q,f}^ω` (`thm:fdfa-to-nba`, `main.tex:616-620`). -/
def fdfaToNBA (F : FDFA Q P Symbol) : NA.Buchi (FDFAToNBAState F) Symbol where
  Tr s a s' := ∃ h : s.1 = s'.1,
    branchTr F s.1.1 s.1.2.val s.2 a (h.symm ▸ s'.2)
  start := {s | s.2 ∈ (fdfaBranchNBA F s.1.1 s.1.2.val).start}
  accept := {s | s.2 = Sum.inr (Sum.inl ())}

/-- State count of `fdfaToNBA F` is bounded by `n k (n + 1 + n k^2)`
(`thm:fdfa-to-nba`, `main.tex:603, 620`). -/
theorem card_fdfaToNBA_le [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol)
    [instF : Fintype (FDFAToNBAState F)] :
    Fintype.card (FDFAToNBAState F) ≤
      F.size.1 * F.size.2 * (F.size.1 + 1 + F.size.1 * F.size.2 ^ 2) := by
  classical
  have hcard : @Fintype.card (FDFAToNBAState F) instF =
      ∑ q : Q, ∑ _f : {f : P q // f ∈ (F.progress q).accept},
        (Fintype.card Q + (1 + Fintype.card Q * (Fintype.card (P q) * Fintype.card (P q)))) := by
    let : Fintype (FDFABranchIdx F) := Sigma.instFintype
    let instState : Fintype (FDFAToNBAState F) := Sigma.instFintype
    have hsub : @Fintype.card (FDFAToNBAState F) instF =
        @Fintype.card (FDFAToNBAState F) instState :=
      @Fintype.card_congr _ _ instF instState (Equiv.refl _)
    rw [hsub]
    change @Fintype.card (Σ i : FDFABranchIdx F, FDFABranchState Q (P i.1)) Sigma.instFintype = _
    rw [Fintype.card_sigma]
    simp only [FDFABranchState, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
    exact Finset.sum_sigma Finset.univ (fun _ : Q => Finset.univ)
      (fun x : FDFABranchIdx F => Fintype.card Q +
        (1 + Fintype.card Q * (Fintype.card (P x.1) * Fintype.card (P x.1))))
  rw [hcard]
  set n := F.size.1
  set k := F.size.2
  have hn : Fintype.card Q = n := (FDFA.size_fst F).symm
  have hsum_le :
      ∑ q : Q, ∑ _f : {f : P q // f ∈ (F.progress q).accept},
        (Fintype.card Q + (1 + Fintype.card Q * (Fintype.card (P q) * Fintype.card (P q)))) ≤
      ∑ _q : Q, k * (n + 1 + n * k ^ 2) := by
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.sum_const, smul_eq_mul]
    have hkq : Fintype.card (P q) ≤ k := by
      rw [show k = Finset.univ.sup fun s : Q => Fintype.card (P s) from FDFA.size_snd F]
      exact Finset.le_sup (f := fun s : Q => Fintype.card (P s)) (Finset.mem_univ q)
    have hfq : Fintype.card {f : P q // f ∈ (F.progress q).accept} ≤ Fintype.card (P q) :=
      Fintype.card_subtype_le _
    have h1 : (Finset.univ : Finset {f : P q // f ∈ (F.progress q).accept}).card ≤ k :=
      le_trans hfq hkq
    have h2 : Fintype.card Q + (1 + Fintype.card Q * (Fintype.card (P q) * Fintype.card (P q))) ≤
        n + 1 + n * k ^ 2 := by
      rw [hn]
      have hsq : Fintype.card (P q) * Fintype.card (P q) ≤ k ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hkq hkq
      have := Nat.mul_le_mul_left n hsq
      omega
    exact Nat.mul_le_mul h1 h2
  calc ∑ q : Q, ∑ _f : {f : P q // f ∈ (F.progress q).accept},
        (Fintype.card Q + (1 + Fintype.card Q * (Fintype.card (P q) * Fintype.card (P q))))
      ≤ ∑ _q : Q, k * (n + 1 + n * k ^ 2) := hsum_le
    _ = n * (k * (n + 1 + n * k ^ 2)) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hn]
    _ = n * k * (n + 1 + n * k ^ 2) := by ring

/-- Concrete `O(n^2 k^3)` bound `≤ 3 * n^2 * k^3` for `1 ≤ n, 1 ≤ k`. -/
theorem card_fdfaToNBA_le_three_mul [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol)
    [Fintype (FDFAToNBAState F)] (hn : 1 ≤ F.size.1) (hk : 1 ≤ F.size.2) :
    Fintype.card (FDFAToNBAState F) ≤ 3 * F.size.1 ^ 2 * F.size.2 ^ 3 := by
  refine (card_fdfaToNBA_le F).trans ?_
  set n := F.size.1
  set k := F.size.2
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have h1 : 1 ≤ n * k ^ 2 := Nat.mul_pos hn hk2
  have h2 : n ≤ n * k ^ 2 := Nat.le_mul_of_pos_right n hk2
  have h3 : n + 1 + n * k ^ 2 ≤ 3 * (n * k ^ 2) := by omega
  calc n * k * (n + 1 + n * k ^ 2)
      ≤ n * k * (3 * (n * k ^ 2)) := Nat.mul_le_mul_left _ h3
    _ = 3 * n ^ 2 * k ^ 3 := by ring

private theorem cast_branchTr {F : FDFA Q P Symbol} {i₁ i₂ j : FDFABranchIdx F}
    {s₁ : FDFABranchState Q (P i₁.1)} {s₂ : FDFABranchState Q (P i₂.1)} {a : Symbol}
    (h₁ : i₁ = j) (h₂ : i₂ = j) (h12 : i₁ = i₂)
    (htr : branchTr F i₁.1 i₁.2.val s₁ a (h12.symm ▸ s₂)) :
    branchTr F j.1 j.2.val (h₁ ▸ s₁) a (h₂ ▸ s₂) := by
  subst h₁; subst h₂; exact htr

private theorem cast_branchAccept {F : FDFA Q P Symbol} {i j : FDFABranchIdx F}
    {s : FDFABranchState Q (P i.1)} (h : i = j) (hs : s = Sum.inr (Sum.inl ())) :
    (h ▸ s : FDFABranchState Q (P j.1)) = Sum.inr (Sum.inl ()) := by
  subst h; exact hs

/-- Exact language of `fdfaToNBA F`: union of `M_q · N_{q,f}^ω` over all `q ∈ Q, f ∈ F_q`
(`main.tex:616`). -/
theorem mem_language_fdfaToNBA [Inhabited Symbol] (F : FDFA Q P Symbol) (w : ωSequence Symbol) :
    w ∈ ωAcceptor.language (fdfaToNBA F) ↔
      ∃ (q : Q) (f : P q), f ∈ (F.progress q).accept ∧ w ∈ langM F q * (langN F q f)^ω := by
  rw [ωAcceptor.mem_language]
  constructor
  · rintro ⟨ss, hrun, hfreq⟩
    set idx := (ss 0).1
    have hidx : ∀ t, (ss t).1 = idx := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact (hrun.trans t).1.symm.trans ih
    let bs : ωSequence (FDFABranchState Q (P idx.1)) :=
      ⟨fun t => (hidx t) ▸ (ss t).2⟩
    have hbrun : (fdfaBranchNBA F idx.1 idx.2.val).Run w bs := by
      refine ⟨?_, fun t => ?_⟩
      · exact hrun.start
      · obtain ⟨heq, htr⟩ := hrun.trans t
        exact cast_branchTr (hidx t) (hidx (t + 1)) heq htr
    have hbfreq : ∃ᶠ t in atTop, bs t ∈ (fdfaBranchNBA F idx.1 idx.2.val).accept := by
      refine hfreq.mono fun t ht => cast_branchAccept (hidx t) ht
    refine ⟨idx.1, idx.2.val, idx.2.prop, ?_⟩
    rw [← language_fdfaBranchNBA F idx.1 idx.2.val, ωAcceptor.mem_language]
    exact ⟨bs, hbrun, hbfreq⟩
  · rintro ⟨q, f, hf, hw⟩
    rw [← language_fdfaBranchNBA F q f, ωAcceptor.mem_language] at hw
    obtain ⟨ss, hrun, hfreq⟩ := hw
    refine ⟨⟨fun t => ⟨⟨q, ⟨f, hf⟩⟩, ss t⟩⟩, ⟨hrun.start, fun t => ⟨rfl, hrun.trans t⟩⟩, hfreq⟩

/-- **Theorem 9 (`thm:fdfa-to-nba`, `main.tex:602-631`)**:
for every saturated finite FDFA `F`, `fdfaToNBA F` characterizes `⟦F⟧`. -/
theorem characterizes_fdfaToNBA [Finite Q] [∀ q, Finite (P q)]
    (F : FDFA Q P Symbol) (hsat : F.IsSaturated) :
    Characterizes F.language (ωAcceptor.language (fdfaToNBA F)) := by
  rw [characterizes_iff]
  intro p
  let : Inhabited Symbol := ⟨p.per.head p.per_ne_nil⟩
  rw [mem_language_fdfaToNBA F p.toOmegaSequence]
  constructor
  · intro hp
    set xy := daNormalize F.leading p
    have hxy_eq : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence F.leading p
    set q := F.leading.mtr F.leading.start xy.pre
    have hq_loop : F.leading.mtr q xy.per = q := daNormalize_mtr_per F.leading p
    have hq_pow : ∀ m, F.leading.mtr q (repeatWord xy.per m) = q := by
      intro m
      rw [mtr_repeatWord]
      induction m with
      | zero => rfl
      | succ c ih => rw [Function.iterate_succ_apply', ih, hq_loop]
    -- For every `i ≥ 1`, `(x, y^i)` represents `x y^ω = p.toOmegaSequence`, hence `P_q(y^i) ∈ F_q`
    have hacc_pow : ∀ i, 1 ≤ i →
        (F.progress q).mtr (F.progress q).start (repeatWord xy.per i) ∈ (F.progress q).accept := by
      intro i hi
      let pi : UpPair Symbol := ⟨xy.pre, repeatWord xy.per i, repeatWord_ne_nil xy.per_ne_nil hi⟩
      have hshift_i := xy.toOmegaSequence_shift_repeat 0 hi
      simp only [repeatWord_zero, List.append_nil] at hshift_i
      have hpi_eq : pi.toOmegaSequence = p.toOmegaSequence := hshift_i.trans hxy_eq
      have hpi_mem : pi ∈ F.language := (hsat.mem_iff hpi_eq).mpr hp
      have hpi_loop : F.leading.mtr F.leading.start pi.pre =
          F.leading.mtr F.leading.start (pi.pre ++ pi.per) := by
        simp only [pi, FLTS.mtr_append_eq]
        exact (hq_pow i).symm
      exact (F.accepts_of_loop pi hpi_loop).mp ((FDFA.mem_language F pi).mp hpi_mem)
    -- Find `h ≥ 1`, `r ≥ 1` such that `P_q(y^h) = P_q(y^{h+r})` (pigeonhole on `P q`)
    let fstep : P q → P q := fun s => (F.progress q).mtr s xy.per
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => fstep^[k + 1] (F.progress q).start)
    have hex_hr : ∃ h r : ℕ, 1 ≤ h ∧ 1 ≤ r ∧
        fstep^[h] (F.progress q).start = fstep^[h + r] (F.progress q).start := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨a + 1, b - a, by omega, by omega, ?_⟩
        rwa [show a + 1 + (b - a) = b + 1 by omega]
      · refine ⟨b + 1, a - b, by omega, by omega, ?_⟩
        rw [show b + 1 + (a - b) = a + 1 by omega]
        exact hab.symm
    obtain ⟨h, r, hh1, hr1, hhr⟩ := hex_hr
    -- Choose `t = h * r`: `t ≥ h ≥ 1`, `r ∣ t`, so `fstep^[t] = fstep^[2*t]`!
    set t := h * r
    have ht1 : 1 ≤ t := Nat.mul_pos hh1 hr1
    have hth : h ≤ t := Nat.le_mul_of_pos_right h (by omega)
    have hshift : ∀ d, fstep^[h + d] (F.progress q).start =
        fstep^[h + r + d] (F.progress q).start := by
      intro d
      induction d with
      | zero => exact hhr
      | succ d ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih]
    have hmul_r : ∀ c, fstep^[t + c * r] (F.progress q).start = fstep^[t] (F.progress q).start := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        have hstep1 : fstep^[t + c * r] (F.progress q).start =
            fstep^[t + (c + 1) * r] (F.progress q).start := by
          have := hshift ((t - h) + c * r)
          have hl : h + (t - h + c * r) = t + c * r := by omega
          have hr' : h + r + (t - h + c * r) = t + (c + 1) * r := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rwa [hl, hr'] at this
        exact hstep1.symm.trans ih
    set f' := (F.progress q).mtr (F.progress q).start (repeatWord xy.per t)
    have hf'_acc : f' ∈ (F.progress q).accept := hacc_pow t ht1
    have hf'_loop : (F.progress q).mtr f' (repeatWord xy.per t) = f' := by
      change (F.progress q).mtr
        ((F.progress q).mtr (F.progress q).start (repeatWord xy.per t)) (repeatWord xy.per t) =
        (F.progress q).mtr (F.progress q).start (repeatWord xy.per t)
      rw [← FLTS.mtr_append_eq, ← repeatWord_add, mtr_repeatWord, mtr_repeatWord]
      exact hmul_r h
    refine ⟨q, f', hf'_acc, ?_⟩
    rw [mem_hmul_omegaPow_iff_of_ultimatelyPeriodic
      (langM_mul_kstar_langN F q f') (langN_mul_kstar_langN F q f') p]
    have hshift_t := xy.toOmegaSequence_shift_repeat 0 ht1
    simp only [repeatWord_zero, List.append_nil] at hshift_t
    refine ⟨xy.pre, rfl, repeatWord xy.per t, ⟨hq_pow t, rfl, hf'_loop⟩,
      repeatWord_ne_nil xy.per_ne_nil ht1, hshift_t.trans hxy_eq⟩
  · rintro ⟨q, f, hf_acc, hw⟩
    rw [mem_hmul_omegaPow_iff_of_ultimatelyPeriodic
      (langM_mul_kstar_langN F q f) (langN_mul_kstar_langN F q f) p] at hw
    obtain ⟨u', hu'M, v', hv'N, hv'_ne, heq⟩ := hw
    let p' : UpPair Symbol := ⟨u', v', hv'_ne⟩
    have hu'q : F.leading.mtr F.leading.start u' = q := hu'M
    have hp'_loop : F.leading.mtr F.leading.start p'.pre =
        F.leading.mtr F.leading.start (p'.pre ++ p'.per) := by
      simp only [p', FLTS.mtr_append_eq, hu'q, hv'N.1]
    have hp'_mem : p' ∈ F.language := by
      rw [FDFA.mem_language, F.accepts_of_loop p' hp'_loop]
      change (F.progress (F.leading.mtr F.leading.start u')).mtr _ v' ∈ _
      rw [hu'q, hv'N.2.1]
      exact hf_acc
    exact (hsat.mem_iff heq).mp hp'_mem

/-- Direction 1 of Theorem 5 (`thm:Characterize`, `main.tex:512`): every saturated finite FDFA
characterizes an $\omega$-regular language. -/
theorem exists_omegaRegular_characterized_by_saturated_fdfa
    {Q Symbol : Type} {P : Q → Type} [Finite Q] [∀ q, Finite (P q)]
    (F : FDFA Q P Symbol) (hsat : F.IsSaturated) :
    ∃ L : ωLanguage Symbol, L.IsRegular ∧ Characterizes F.language L := by
  refine ⟨ωAcceptor.language (fdfaToNBA F), ?_, characterizes_fdfaToNBA F hsat⟩
  rw [ωLanguage.isRegular_iff]
  exact ⟨FDFAToNBAState F, inferInstance, fdfaToNBA F, rfl⟩

end FdfaToNBA

end Papers.arxiv_1612_08154
