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

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Families of DFAs (FDFAs) and Deterministic $\omega$-Automata

Core definitions and basic API for `arXiv:1612.08154` (*Families of DFAs as Acceptors of
$\omega$-Regular Languages* by Dana Angluin, Udi Boker, and Dana Fisman), covering Preliminaries
(`main.tex:232-251`), Section 3 (`sec:fdfas`, Definition 1, `main.tex:266-275`, and Figure 1,
`main.tex:278-358`), and Definition 2 (`main.tex:506-508`).

We reuse `Cslib.Automata.DA`, `Cslib.Automata.DA.FinAcc`, `Cslib.Automata.DA.Buchi`,
`Cslib.Automata.DA.Muller`, `Cslib.Automata.NA.Buchi`, `Cslib.Automata.ωAcceptor`,
`Cslib.ωSequence`, and `Cslib.ωLanguage` directly, and add deterministic co-Büchi (`CoBuchiDA`),
parity (`ParityDA`), Rabin (`RabinDA`), and Streett (`StreettDA`) acceptors alongside
ultimately periodic word pairs (`UpPair`), normalization (`daNormalize`), families of DFAs
(`FDFA`), saturation (`FDFA.IsSaturated`), and characterization (`Characterizes`).

## Main definitions

- `Papers.arxiv_1612_08154.repeatWord`: finite repetition $v^k$ of a word.
- `Papers.arxiv_1612_08154.UpPair`: pairs $(u, v) \in \Sigma^* \times \Sigma^+$ representing
  ultimately periodic words $u v^\omega$.
- `Papers.arxiv_1612_08154.CoBuchiDA`, `ParityDA`, `RabinDA`, `StreettDA`: deterministic
  $\omega$-automata extending `Cslib.Automata.DA`.
- `Papers.arxiv_1612_08154.FDFA`: a family of DFAs $(\mathcal{Q}, \mathbf{P})$.
- `Papers.arxiv_1612_08154.daNormalize`: normalization of a pair $(u, v)$ with respect to a
  finite deterministic leading automaton.
- `Papers.arxiv_1612_08154.FDFA.language`, `FDFA.IsSaturated`, `FDFA.size`: acceptance,
  saturation, and size $(|\mathcal{Q}|, \max_q |\mathcal{P}_q|)$.
- `Papers.arxiv_1612_08154.Characterizes`: characterization of an $\omega$-language by a set
  of ultimately periodic pairs.
-/

public section

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.ωSequence Filter

/-! ### Finite word repetition and ultimately periodic pairs -/

/-- The `k`-fold concatenation `v^k` of a finite word `v`. -/
def repeatWord {Symbol : Type*} (v : List Symbol) : ℕ → List Symbol
  | 0 => []
  | k + 1 => v ++ repeatWord v k

@[simp]
theorem repeatWord_zero {Symbol : Type*} (v : List Symbol) : repeatWord v 0 = [] := by rfl

@[simp]
theorem repeatWord_succ {Symbol : Type*} (v : List Symbol) (k : ℕ) :
    repeatWord v (k + 1) = v ++ repeatWord v k := by rfl

theorem repeatWord_one {Symbol : Type*} (v : List Symbol) : repeatWord v 1 = v := by
  simp [repeatWord]

@[simp]
theorem length_repeatWord {Symbol : Type*} (v : List Symbol) (k : ℕ) :
    (repeatWord v k).length = k * v.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [repeatWord_succ, List.length_append, ih]
    ring

theorem repeatWord_add {Symbol : Type*} (v : List Symbol) (m n : ℕ) :
    repeatWord v (m + n) = repeatWord v m ++ repeatWord v n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, repeatWord_succ, repeatWord_succ, ih, List.append_assoc]

theorem repeatWord_succ_right {Symbol : Type*} (v : List Symbol) (k : ℕ) :
    repeatWord v (k + 1) = repeatWord v k ++ v := by
  rw [repeatWord_add, repeatWord_one]

theorem repeatWord_mul {Symbol : Type*} (v : List Symbol) (m n : ℕ) :
    repeatWord v (m * n) = repeatWord (repeatWord v m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, repeatWord_add, ih, repeatWord_succ_right]

theorem repeatWord_ne_nil {Symbol : Type*} {v : List Symbol} (hv : v ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    repeatWord v k ≠ [] := by
  intro h
  have hlen : (repeatWord v k).length = 0 := by simp [h]
  rw [length_repeatWord] at hlen
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have : 0 < k * v.length := Nat.mul_pos (by omega) hvpos
  omega

theorem mem_repeatWord {Symbol : Type*} {v : List Symbol} {k : ℕ} (hk : 1 ≤ k) {a : Symbol} :
    a ∈ repeatWord v k ↔ a ∈ v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [repeatWord_succ, List.mem_append, ih (by omega), or_self]

theorem getElem_repeatWord {Symbol : Type*} {v : List Symbol} (hv : v ≠ []) (k i : ℕ)
    (hi : i < (repeatWord v k).length) :
    (repeatWord v k)[i] = v[i % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv)) := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [repeatWord_succ]
    by_cases hlt : i < v.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hge : v.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hi' : i - v.length < (repeatWord v k).length := by
        rw [length_repeatWord] at hi ⊢
        rw [Nat.succ_mul] at hi
        omega
      rw [ih (i - v.length) hi']
      congr 1
      rw [Nat.mod_eq_sub_mod hge]

theorem mtr_repeatWord {State Symbol : Type*} (da : DA State Symbol) (q : State)
    (v : List Symbol) (k : ℕ) :
    da.mtr q (repeatWord v k) = (fun s => da.mtr s v)^[k] q := by
  induction k generalizing q with
  | zero => simp [FLTS.mtr_nil_eq]
  | succ k ih =>
    rw [repeatWord_succ, FLTS.mtr_append_eq, ih, Function.iterate_succ_apply]

/-- A pair `(u, v) ∈ Σ* × Σ+` representing the ultimately periodic word `u v^ω`. -/
@[ext]
structure UpPair (Symbol : Type*) where
  /-- The finite prefix `u ∈ Σ*`. -/
  pre : List Symbol
  /-- The nonempty finite period `v ∈ Σ+`. -/
  per : List Symbol
  /-- The period is nonempty. -/
  per_ne_nil : per ≠ []

namespace UpPair

variable {Symbol : Type*}

/-- Positive length of the period of an `UpPair`. -/
theorem per_length_pos (p : UpPair Symbol) : 0 < p.per.length :=
  List.length_pos_iff.mpr p.per_ne_nil

/-- The ultimately periodic $\omega$-word `u v^ω` represented by `p = (u, v)`. -/
def toOmegaSequence (p : UpPair Symbol) : ωSequence Symbol :=
  ⟨fun k =>
    if h : k < p.pre.length then
      p.pre[k]
    else
      p.per[(k - p.pre.length) % p.per.length]'(Nat.mod_lt _ p.per_length_pos)⟩

theorem toOmegaSequence_lt (p : UpPair Symbol) {k : ℕ} (hk : k < p.pre.length) :
    p.toOmegaSequence k = p.pre[k] := by
  change (if h : k < p.pre.length then _ else _) = _
  exact dite_eq_left hk

theorem toOmegaSequence_ge (p : UpPair Symbol) {k : ℕ} (hk : p.pre.length ≤ k) :
    p.toOmegaSequence k =
      p.per[(k - p.pre.length) % p.per.length]'(Nat.mod_lt _ p.per_length_pos) := by
  change (if h : k < p.pre.length then _ else _) = _
  exact dite_eq_right (Nat.not_lt.mpr hk)

theorem toOmegaSequence_add_pre (p : UpPair Symbol) (k : ℕ) :
    p.toOmegaSequence (p.pre.length + k) =
      p.per[k % p.per.length]'(Nat.mod_lt _ p.per_length_pos) := by
  rw [toOmegaSequence_ge p (Nat.le_add_right _ _)]
  simp

theorem toOmegaSequence_periodic (p : UpPair Symbol) {k : ℕ} (hk : p.pre.length ≤ k) (m : ℕ) :
    p.toOmegaSequence (k + m * p.per.length) = p.toOmegaSequence k := by
  rw [toOmegaSequence_ge p (by omega), toOmegaSequence_ge p hk]
  congr 1
  have hsub : k + m * p.per.length - p.pre.length = (k - p.pre.length) + m * p.per.length := by
    omega
  rw [hsub, Nat.add_mul_mod_self_right]

theorem toOmegaSequence_shift_repeat (p : UpPair Symbol) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (UpPair.mk (p.pre ++ repeatWord p.per i) (repeatWord p.per j)
      (repeatWord_ne_nil p.per_ne_nil hj)).toOmegaSequence = p.toOmegaSequence := by
  ext k
  by_cases h1 : k < p.pre.length
  · have h2 : k < (p.pre ++ repeatWord p.per i).length := by simp; omega
    rw [toOmegaSequence_lt _ h2, toOmegaSequence_lt _ h1, List.getElem_append_left h1]
  · have hge1 : p.pre.length ≤ k := Nat.le_of_not_lt h1
    by_cases h2 : k < (p.pre ++ repeatWord p.per i).length
    · rw [toOmegaSequence_lt _ h2, toOmegaSequence_ge _ hge1, List.getElem_append_right hge1]
      rw [getElem_repeatWord p.per_ne_nil]
    · have hge2 : (p.pre ++ repeatWord p.per i).length ≤ k := Nat.le_of_not_lt h2
      rw [toOmegaSequence_ge _ hge2, toOmegaSequence_ge _ hge1]
      rw [getElem_repeatWord p.per_ne_nil]
      congr 1
      simp only [List.length_append, length_repeatWord] at hge2 ⊢
      rw [Nat.mod_mul_left_mod]
      have hsub : k - p.pre.length =
          (k - (p.pre.length + i * p.per.length)) + i * p.per.length := by
        omega
      rw [hsub, Nat.add_mul_mod_self_right]

theorem toOmegaSequence_rotate (x y' y'' : List Symbol) (hy : y' ++ y'' ≠ []) (i : ℕ)
    {j : ℕ} (hj : 1 ≤ j) :
    (UpPair.mk (x ++ repeatWord (y' ++ y'') i ++ y') (repeatWord (y'' ++ y') j)
      (repeatWord_ne_nil (by
        intro h
        have h1 : y'' = [] ∧ y' = [] := List.append_eq_nil_iff.mp h
        exact hy (by simp [h1.1, h1.2])) hj)).toOmegaSequence =
    (UpPair.mk x (y' ++ y'') hy).toOmegaSequence := by
  have hrot_ne : y'' ++ y' ≠ [] := by
    intro h
    have h1 : y'' = [] ∧ y' = [] := List.append_eq_nil_iff.mp h
    exact hy (by simp [h1.1, h1.2])
  have hstep :
      (UpPair.mk (x ++ repeatWord (y' ++ y'') i ++ y') (y'' ++ y') hrot_ne).toOmegaSequence =
      (UpPair.mk x (y' ++ y'') hy).toOmegaSequence := by
    have h1 := toOmegaSequence_shift_repeat (UpPair.mk x (y' ++ y'') hy) i (j := 1) le_rfl
    have hpair_eq :
        (UpPair.mk (x ++ repeatWord (y' ++ y'') i) (repeatWord (y' ++ y'') 1)
          (repeatWord_ne_nil hy le_rfl)) =
        UpPair.mk (x ++ repeatWord (y' ++ y'') i) (y' ++ y'') hy := by
      ext <;> simp
    rw [hpair_eq] at h1
    rw [← h1]
    ext k
    set u := x ++ repeatWord (y' ++ y'') i
    have hlen_eq : (y'' ++ y').length = (y' ++ y'').length := by
      simp [Nat.add_comm]
    by_cases hk1 : k < u.length
    · have hk2 : k < (u ++ y').length := by simp; omega
      rw [toOmegaSequence_lt _ hk2, toOmegaSequence_lt _ hk1, List.getElem_append_left hk1]
    · have hge1 : u.length ≤ k := Nat.le_of_not_lt hk1
      by_cases hk2 : k < (u ++ y').length
      · rw [toOmegaSequence_lt _ hk2, toOmegaSequence_ge _ hge1, List.getElem_append_right hge1]
        have hlt_y' : k - u.length < y'.length := by simp at hk2; omega
        have hlt_yy : k - u.length < (y' ++ y'').length := by simp; omega
        simp only [Nat.mod_eq_of_lt hlt_yy]
        rw [List.getElem_append_left hlt_y']
      · have hge2 : (u ++ y').length ≤ k := Nat.le_of_not_lt hk2
        rw [toOmegaSequence_ge _ hge2, toOmegaSequence_ge _ hge1]
        simp only [List.length_append] at hge2 ⊢
        set r := (k - (u.length + y'.length)) % (y''.length + y'.length)
        have hr_lt : r < y''.length + y'.length := by
          have hpos : 0 < y''.length + y'.length := by
            simpa [List.length_append] using List.length_pos_iff.mpr hrot_ne
          exact Nat.mod_lt _ hpos
        have hsub : k - u.length = (k - (u.length + y'.length)) + y'.length := by omega
        by_cases hr : r < y''.length
        · rw [List.getElem_append_left hr]
          have hmod : (k - u.length) % (y'.length + y''.length) = y'.length + r := by
            rw [hsub, show y'.length + y''.length = y''.length + y'.length by omega]
            have hq := Nat.div_add_mod (k - (u.length + y'.length)) (y''.length + y'.length)
            have hdiv : k - (u.length + y'.length) + y'.length =
                (y'.length + r) + (y''.length + y'.length) *
                  ((k - (u.length + y'.length)) / (y''.length + y'.length)) := by omega
            rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        · have hr_ge : y''.length ≤ r := Nat.le_of_not_lt hr
          rw [List.getElem_append_right hr_ge]
          have hmod : (k - u.length) % (y'.length + y''.length) = r - y''.length := by
            rw [hsub, show y'.length + y''.length = y''.length + y'.length by omega]
            have hq := Nat.div_add_mod (k - (u.length + y'.length)) (y''.length + y'.length)
            have hdiv : k - (u.length + y'.length) + y'.length =
                (r - y''.length) + (y''.length + y'.length) *
                  ((k - (u.length + y'.length)) / (y''.length + y'.length) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [List.getElem_append_left (by omega)]
  have h2 := toOmegaSequence_shift_repeat
    (UpPair.mk (x ++ repeatWord (y' ++ y'') i ++ y') (y'' ++ y') hrot_ne) 0 hj
  simp only [repeatWord_zero, List.append_nil] at h2
  exact h2.trans hstep

theorem extract_toOmegaSequence_prefix (p : UpPair Symbol) :
    p.toOmegaSequence.extract 0 p.pre.length = p.pre := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hget : (p.toOmegaSequence.extract 0 p.pre.length)[i] = p.toOmegaSequence i := by
      simpa using ωSequence.get_extract (xs := p.toOmegaSequence) (m := 0) (n := p.pre.length)
        (k := i) (by omega)
    rw [hget, toOmegaSequence_lt _ hi2]

theorem extract_toOmegaSequence_period (p : UpPair Symbol) (m : ℕ) :
    p.toOmegaSequence.extract (p.pre.length + m * p.per.length)
      (p.pre.length + (m + 1) * p.per.length) = p.per := by
  have hlen : p.pre.length + (m + 1) * p.per.length - (p.pre.length + m * p.per.length) =
      p.per.length := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hget : (p.toOmegaSequence.extract (p.pre.length + m * p.per.length)
        (p.pre.length + (m + 1) * p.per.length))[i] =
        p.toOmegaSequence (p.pre.length + m * p.per.length + i) :=
      ωSequence.get_extract (xs := p.toOmegaSequence)
        (m := p.pre.length + m * p.per.length)
        (n := p.pre.length + (m + 1) * p.per.length) (k := i) (by omega)
    rw [hget]
    have hrew : p.pre.length + m * p.per.length + i = p.pre.length + (i + m * p.per.length) := by
      omega
    rw [hrew, toOmegaSequence_add_pre]
    congr 1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]

theorem extract_toOmegaSequence_prefix_repeat (p : UpPair Symbol) (m : ℕ) :
    p.toOmegaSequence.extract 0 (p.pre.length + m * p.per.length) =
      p.pre ++ repeatWord p.per m := by
  induction m with
  | zero =>
    simp [extract_toOmegaSequence_prefix]
  | succ m ih =>
    have hsplit : p.toOmegaSequence.extract 0 (p.pre.length + (m + 1) * p.per.length) =
        p.toOmegaSequence.extract 0 (p.pre.length + m * p.per.length) ++
        p.toOmegaSequence.extract (p.pre.length + m * p.per.length)
          (p.pre.length + (m + 1) * p.per.length) := by
      rw [ωSequence.append_extract_extract]
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsplit, ih, extract_toOmegaSequence_period, repeatWord_succ_right, List.append_assoc]

/-- The letters occurring infinitely often in `u v^ω` are precisely the letters in `v`. -/
theorem infOcc_toOmegaSequence (p : UpPair Symbol) :
    p.toOmegaSequence.infOcc = {a | a ∈ p.per} := by
  ext a
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
  constructor
  · intro h
    obtain ⟨k, hk, hka⟩ := h p.pre.length
    rw [toOmegaSequence_ge p hk] at hka
    rw [← hka]
    exact List.getElem_mem _
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    intro N
    refine ⟨p.pre.length + N * p.per.length + i, ?_, ?_⟩
    · have hvpos := p.per_length_pos
      have : N ≤ N * p.per.length := Nat.le_mul_of_pos_right N hvpos
      omega
    · have hrew : p.pre.length + N * p.per.length + i =
          p.pre.length + (i + N * p.per.length) := by omega
      rw [hrew, toOmegaSequence_add_pre]
      congr 1
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

end UpPair

/-- An $\omega$-word is *ultimately periodic* if it is represented by some `UpPair`. -/
def IsUltimatelyPeriodic {Symbol : Type*} (w : ωSequence Symbol) : Prop :=
  ∃ p : UpPair Symbol, p.toOmegaSequence = w

/-! ### Additional deterministic $\omega$-automata extending `Cslib.Automata.DA` -/

/-- Deterministic co-Büchi automaton (DCA): accepts an $\omega$-word iff its unique run visits
`accept` only finitely many times (`main.tex:243`). -/
structure CoBuchiDA (State Symbol : Type*) extends DA State Symbol where
  /-- The set of states that may be visited only finitely often on an accepting run. -/
  accept : Set State

namespace CoBuchiDA

instance {State Symbol : Type*} : ωAcceptor (CoBuchiDA State Symbol) Symbol where
  Accepts a xs := ∀ᶠ k in atTop, a.run xs k ∉ a.accept

theorem accepts_iff {State Symbol : Type*} (a : CoBuchiDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔ ∀ᶠ k in atTop, a.run xs k ∉ a.accept := Iff.rfl

end CoBuchiDA

/-- Deterministic parity automaton (DPA) with `colors` colors `[1..colors]` (`main.tex:243`):
a run is accepting iff the minimal color visited infinitely often is odd. -/
structure ParityDA (State Symbol : Type*) extends DA State Symbol where
  /-- Upper bound `k` on the colors `[1..k]`. -/
  colors : ℕ
  /-- Coloring `κ : Q → [1..k]`. -/
  color : State → ℕ
  /-- Every color is at least `1`. -/
  color_pos : ∀ q, 1 ≤ color q
  /-- Every color is at most `colors`. -/
  color_le : ∀ q, color q ≤ colors

namespace ParityDA

instance {State Symbol : Type*} : ωAcceptor (ParityDA State Symbol) Symbol where
  Accepts a xs :=
    ∃ c, Odd c ∧ (∃ᶠ k in atTop, a.color (a.run xs k) = c) ∧
      ∀ c' < c, ¬∃ᶠ k in atTop, a.color (a.run xs k) = c'

theorem accepts_iff {State Symbol : Type*} (a : ParityDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∃ c, Odd c ∧ (∃ᶠ k in atTop, a.color (a.run xs k) = c) ∧
        ∀ c' < c, ¬∃ᶠ k in atTop, a.color (a.run xs k) = c' := Iff.rfl

/-- For a finite DPA, every infinite run has a unique minimal color visited infinitely often. -/
theorem exists_min_inf_color {State Symbol : Type*} [Finite State]
    (a : ParityDA State Symbol) (xs : ωSequence Symbol) :
    ∃ c, (∃ᶠ k in atTop, a.color (a.run xs k) = c) ∧
      ∀ c' < c, ¬∃ᶠ k in atTop, a.color (a.run xs k) = c' := by
  classical
  have hfreq : ∃ᶠ k in atTop, a.run xs k ∈ (Set.univ : Set State) :=
    Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
  obtain ⟨q, -, hq⟩ := ωSequence.frequently_in_finite_type.mp hfreq
  have hex : ∃ c, ∃ᶠ k in atTop, a.color (a.run xs k) = c :=
    ⟨a.color q, hq.mono fun _ hk => congrArg a.color hk⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun c' hc' => Nat.find_min hex hc'⟩

/-- Acceptance of a finite DPA depends only on `infOcc` of its run. -/
theorem accepts_iff_infOcc {State Symbol : Type*} [Finite State]
    (a : ParityDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∃ c, Odd c ∧ (∃ q ∈ (a.run xs).infOcc, a.color q = c) ∧
        ∀ c' < c, ∀ q ∈ (a.run xs).infOcc, a.color q ≠ c' := by
  have hcol (c : ℕ) : (∃ᶠ k in atTop, a.color (a.run xs k) = c) ↔
      ∃ q ∈ (a.run xs).infOcc, a.color q = c := by
    have h := ωSequence.frequently_in_finite_type (s := {q | a.color q = c}) (xs := a.run xs)
    constructor
    · intro hf
      obtain ⟨q, hqc, hqi⟩ := h.mp hf
      exact ⟨q, hqi, hqc⟩
    · rintro ⟨q, hqi, hqc⟩
      exact h.mpr ⟨q, hqc, hqi⟩
  simp only [accepts_iff, hcol]
  constructor
  · rintro ⟨c, hodd, h1, h2⟩
    exact ⟨c, hodd, h1, fun c' hc' q hq hqc => h2 c' hc' ⟨q, hq, hqc⟩⟩
  · rintro ⟨c, hodd, h1, h2⟩
    exact ⟨c, hodd, h1, fun c' hc' ⟨q, hq, hqc⟩ => h2 c' hc' q hq hqc⟩

/-- Change the initial state of a DPA to `q`. -/
def withStart {State Symbol : Type*} (a : ParityDA State Symbol) (q : State) :
    ParityDA State Symbol :=
  { a with start := q }

end ParityDA

/-- Deterministic Rabin automaton (DRA): accepts iff for some pair `(bad i, good i)`, `bad i`
is visited finitely often and `good i` is visited infinitely often (`main.tex:830`). -/
structure RabinDA (State Symbol : Type*) extends DA State Symbol where
  /-- Number of Rabin pairs. -/
  numPairs : ℕ
  /-- Rejected sets `E_i` (must be visited finitely often). -/
  bad : Fin numPairs → Set State
  /-- Accepting sets `F_i` (must be visited infinitely often). -/
  good : Fin numPairs → Set State

namespace RabinDA

instance {State Symbol : Type*} : ωAcceptor (RabinDA State Symbol) Symbol where
  Accepts a xs :=
    ∃ i, (∀ᶠ k in atTop, a.run xs k ∉ a.bad i) ∧ (∃ᶠ k in atTop, a.run xs k ∈ a.good i)

theorem accepts_iff {State Symbol : Type*} (a : RabinDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∃ i, (∀ᶠ k in atTop, a.run xs k ∉ a.bad i) ∧ (∃ᶠ k in atTop, a.run xs k ∈ a.good i) :=
  Iff.rfl

/-- Acceptance of a finite DRA depends only on `infOcc` of its run. -/
theorem accepts_iff_infOcc {State Symbol : Type*} [Finite State]
    (a : RabinDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∃ i, ((a.run xs).infOcc ∩ a.bad i = ∅) ∧ ((a.run xs).infOcc ∩ a.good i).Nonempty := by
  have hfreq (s : Set State) : (∃ᶠ k in atTop, a.run xs k ∈ s) ↔
      ((a.run xs).infOcc ∩ s).Nonempty := by
    rw [ωSequence.frequently_in_finite_type]
    exact ⟨fun ⟨q, hqs, hqi⟩ => ⟨q, hqi, hqs⟩, fun ⟨q, hqi, hqs⟩ => ⟨q, hqs, hqi⟩⟩
  have hev (s : Set State) : (∀ᶠ k in atTop, a.run xs k ∉ s) ↔
      (a.run xs).infOcc ∩ s = ∅ := by
    rw [← Filter.not_frequently, hfreq, Set.not_nonempty_iff_eq_empty]
  simp only [accepts_iff, hev, hfreq]

/-- Change the initial state of a DRA to `q`. -/
def withStart {State Symbol : Type*} (a : RabinDA State Symbol) (q : State) :
    RabinDA State Symbol :=
  { a with start := q }

end RabinDA

/-- Deterministic Streett automaton (DSA): accepts iff for every pair `(bad i, good i)`, if
`bad i` is visited infinitely often then `good i` is visited infinitely often (`main.tex:830`). -/
structure StreettDA (State Symbol : Type*) extends DA State Symbol where
  /-- Number of Streett pairs. -/
  numPairs : ℕ
  /-- Trigger sets `E_i`. -/
  bad : Fin numPairs → Set State
  /-- Response sets `F_i`. -/
  good : Fin numPairs → Set State

namespace StreettDA

instance {State Symbol : Type*} : ωAcceptor (StreettDA State Symbol) Symbol where
  Accepts a xs :=
    ∀ i, (∀ᶠ k in atTop, a.run xs k ∉ a.bad i) ∨ (∃ᶠ k in atTop, a.run xs k ∈ a.good i)

theorem accepts_iff {State Symbol : Type*} (a : StreettDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∀ i, (∀ᶠ k in atTop, a.run xs k ∉ a.bad i) ∨ (∃ᶠ k in atTop, a.run xs k ∈ a.good i) :=
  Iff.rfl

/-- Acceptance of a finite DSA depends only on `infOcc` of its run. -/
theorem accepts_iff_infOcc {State Symbol : Type*} [Finite State]
    (a : StreettDA State Symbol) (xs : ωSequence Symbol) :
    ωAcceptor.Accepts a xs ↔
      ∀ i, ((a.run xs).infOcc ∩ a.bad i = ∅) ∨ ((a.run xs).infOcc ∩ a.good i).Nonempty := by
  have hfreq (s : Set State) : (∃ᶠ k in atTop, a.run xs k ∈ s) ↔
      ((a.run xs).infOcc ∩ s).Nonempty := by
    rw [ωSequence.frequently_in_finite_type]
    exact ⟨fun ⟨q, hqs, hqi⟩ => ⟨q, hqi, hqs⟩, fun ⟨q, hqi, hqs⟩ => ⟨q, hqs, hqi⟩⟩
  have hev (s : Set State) : (∀ᶠ k in atTop, a.run xs k ∉ s) ↔
      (a.run xs).infOcc ∩ s = ∅ := by
    rw [← Filter.not_frequently, hfreq, Set.not_nonempty_iff_eq_empty]
  simp only [accepts_iff, hev, hfreq]

/-- Change the initial state of a DSA to `q`. -/
def withStart {State Symbol : Type*} (a : StreettDA State Symbol) (q : State) :
    StreettDA State Symbol :=
  { a with start := q }

end StreettDA

/-! ### Normalization of `(u, v)` with respect to a finite deterministic automaton -/

section Normalization

variable {Q Symbol : Type*}

/-- State reached by `da` after reading `u v^k`. -/
def daStepIter (da : DA Q Symbol) (p : UpPair Symbol) (k : ℕ) : Q :=
  da.mtr da.start (p.pre ++ repeatWord p.per k)

theorem daStepIter_eq (da : DA Q Symbol) (p : UpPair Symbol) (k : ℕ) :
    daStepIter da p k = da.mtr da.start (p.pre ++ repeatWord p.per k) := by rfl

theorem daStepIter_zero (da : DA Q Symbol) (p : UpPair Symbol) :
    daStepIter da p 0 = da.mtr da.start p.pre := by
  simp [daStepIter]

theorem daStepIter_succ (da : DA Q Symbol) (p : UpPair Symbol) (k : ℕ) :
    daStepIter da p (k + 1) = da.mtr (daStepIter da p k) p.per := by
  rw [daStepIter, repeatWord_succ_right, ← List.append_assoc, FLTS.mtr_append_eq, daStepIter]

theorem daStepIter_eq_iterate (da : DA Q Symbol) (p : UpPair Symbol) (k : ℕ) :
    daStepIter da p k = (fun q => da.mtr q p.per)^[k] (da.mtr da.start p.pre) := by
  rw [daStepIter, FLTS.mtr_append_eq, mtr_repeatWord]

/-- For a deterministic function on a finite type, iterates eventually enter a unique cycle. -/
private theorem exists_repeat_of_finite [Finite Q] (f : Q → Q) (q₀ : Q) :
    ∃ i, ∃ j, 1 ≤ j ∧ f^[i] q₀ = f^[i + j] q₀ := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] q₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b - a, by omega, by rwa [Nat.add_sub_cancel' (le_of_lt hlt)]⟩
  · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hab.symm⟩

/-- Every pair `(u, v)` has a repetition `da(u v^i) = da(u v^{i+j})` with `j ≥ 1`. -/
theorem exists_daStepIter_repeat [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    ∃ i, ∃ j, 1 ≤ j ∧ daStepIter da p i = daStepIter da p (i + j) := by
  obtain ⟨i, j, hj, hij⟩ :=
    exists_repeat_of_finite (fun q => da.mtr q p.per) (da.mtr da.start p.pre)
  exact ⟨i, j, hj, by simpa only [daStepIter_eq_iterate] using hij⟩

/-- The smallest `i ≥ 0` such that `da(u v^i)` repeats later (`main.tex:269`). -/
noncomputable def normPrefixIdx [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) : ℕ := by
  classical
  exact Nat.find (exists_daStepIter_repeat da p)

/-- The smallest `j ≥ 1` such that `da(u v^i) = da(u v^{i+j})` for `i = normPrefixIdx`. -/
noncomputable def normPeriodIdx [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) : ℕ := by
  classical
  exact Nat.find (Nat.find_spec (exists_daStepIter_repeat da p))

theorem normPeriodIdx_pos [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    1 ≤ normPeriodIdx da p := by
  classical
  exact (Nat.find_spec (Nat.find_spec (exists_daStepIter_repeat da p))).1

theorem daStepIter_norm_eq [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    daStepIter da p (normPrefixIdx da p) =
      daStepIter da p (normPrefixIdx da p + normPeriodIdx da p) := by
  classical
  exact (Nat.find_spec (Nat.find_spec (exists_daStepIter_repeat da p))).2

theorem normPrefixIdx_le [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) {i j : ℕ}
    (hj : 1 ≤ j) (hij : daStepIter da p i = daStepIter da p (i + j)) :
    normPrefixIdx da p ≤ i := by
  classical
  exact Nat.find_min' (exists_daStepIter_repeat da p) ⟨j, hj, hij⟩

theorem daStepIter_add_of_eq (da : DA Q Symbol) (p : UpPair Symbol) {a b : ℕ}
    (h : daStepIter da p a = daStepIter da p b) (d : ℕ) :
    daStepIter da p (a + d) = daStepIter da p (b + d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, daStepIter_succ, daStepIter_succ, ih]

theorem daStepIter_add_mul_of_eq (da : DA Q Symbol) (p : UpPair Symbol) {a j : ℕ}
    (h : daStepIter da p a = daStepIter da p (a + j)) (m : ℕ) :
    daStepIter da p (a + m * j) = daStepIter da p a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a + (m + 1) * j = a + j + m * j := by ring
    rw [h1, ← daStepIter_add_of_eq da p h (m * j), ih]

/-- Componentwise rho-characterization of `(normPrefixIdx, normPeriodIdx)`:
`da(u v^a) = da(u v^{a+b})` (for `b ≥ 1`) iff `i ≤ a` and `j ∣ b` (`main.tex:269`). -/
theorem daStepIter_eq_iff_norm [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol)
    {a b : ℕ} (hb : 1 ≤ b) :
    daStepIter da p a = daStepIter da p (a + b) ↔
      normPrefixIdx da p ≤ a ∧ normPeriodIdx da p ∣ b := by
  set i := normPrefixIdx da p
  set j := normPeriodIdx da p
  have hj : 1 ≤ j := normPeriodIdx_pos da p
  have hij : daStepIter da p i = daStepIter da p (i + j) := daStepIter_norm_eq da p
  constructor
  · intro hab
    have hia : i ≤ a := normPrefixIdx_le da p hb hab
    refine ⟨hia, ?_⟩
    have hbi : daStepIter da p i = daStepIter da p (i + b) := by
      obtain ⟨m, hm⟩ : ∃ m, a ≤ i + m * j := ⟨a, by nlinarith⟩
      have h1 : daStepIter da p i = daStepIter da p (i + m * j) :=
        (daStepIter_add_mul_of_eq da p hij m).symm
      have h2 : daStepIter da p (i + m * j) = daStepIter da p (i + m * j + b) := by
        have hstep := daStepIter_add_of_eq da p hab (i + m * j - a)
        have hl : a + (i + m * j - a) = i + m * j := by omega
        have hr : a + b + (i + m * j - a) = i + m * j + b := by omega
        rwa [hl, hr] at hstep
      have h3 : daStepIter da p (i + m * j + b) = daStepIter da p (i + b) := by
        have hrew : i + m * j + b = (i + b) + m * j := by omega
        rw [hrew]
        have hshift : daStepIter da p (i + b) = daStepIter da p ((i + b) + j) := by
          have := daStepIter_add_of_eq da p hij b
          rwa [show i + j + b = i + b + j by omega] at this
        exact daStepIter_add_mul_of_eq da p hshift m
      exact h1.trans (h2.trans h3)
    have hmod : daStepIter da p i = daStepIter da p (i + b % j) := by
      have hdiv := Nat.div_add_mod b j
      have hrew : i + b = (i + b % j) + (b / j) * j := by
        have : j * (b / j) = (b / j) * j := Nat.mul_comm _ _
        omega
      rw [hrew] at hbi
      have hshift : daStepIter da p (i + b % j) = daStepIter da p ((i + b % j) + j) := by
        have := daStepIter_add_of_eq da p hij (b % j)
        rwa [show i + j + b % j = i + b % j + j by omega] at this
      exact hbi.trans (daStepIter_add_mul_of_eq da p hshift (b / j))
    by_contra hndvd
    have hrpos : 1 ≤ b % j := by
      have : b % j ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hrlt : b % j < j := Nat.mod_lt b (by omega)
    classical
    exact Nat.find_min (Nat.find_spec (exists_daStepIter_repeat da p)) hrlt ⟨hrpos, hmod⟩
  · rintro ⟨hia, ⟨m, rfl⟩⟩
    have hshift : daStepIter da p a = daStepIter da p (a + j) := by
      have := daStepIter_add_of_eq da p hij (a - i)
      have hl : i + (a - i) = a := by omega
      have hr : i + j + (a - i) = a + j := by omega
      rwa [hl, hr] at this
    rw [Nat.mul_comm]
    exact (daStepIter_add_mul_of_eq da p hshift m).symm

/-- Componentwise minimality of `normPeriodIdx`. -/
theorem normPeriodIdx_le [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) {i j : ℕ}
    (hj : 1 ≤ j) (hij : daStepIter da p i = daStepIter da p (i + j)) :
    normPeriodIdx da p ≤ j :=
  Nat.le_of_dvd (by omega) ((daStepIter_eq_iff_norm da p hj).mp hij).2

/-- Upper bound `normPrefixIdx da p + normPeriodIdx da p ≤ Fintype.card Q` (pigeonhole). -/
theorem normPrefixIdx_add_normPeriodIdx_le [Fintype Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    normPrefixIdx da p + normPeriodIdx da p ≤ Fintype.card Q := by
  set i := normPrefixIdx da p
  set j := normPeriodIdx da p
  have hinj : Function.Injective (fun t : Fin (i + j) => daStepIter da p t.val) := by
    intro a b hab
    by_contra hne
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 : daStepIter da p a.val = daStepIter da p (a.val + (b.val - a.val)) := by
        rwa [Nat.add_sub_cancel' (le_of_lt hlt)]
      obtain ⟨hia, hjdvd⟩ := (daStepIter_eq_iff_norm da p (by omega)).mp h1
      have hle : j ≤ b.val - a.val := Nat.le_of_dvd (by omega) hjdvd
      omega
    · have h1 : daStepIter da p b.val = daStepIter da p (b.val + (a.val - b.val)) := by
        rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hab.symm
      obtain ⟨hib, hjdvd⟩ := (daStepIter_eq_iff_norm da p (by omega)).mp h1
      have hle : j ≤ a.val - b.val := Nat.le_of_dvd (by omega) hjdvd
      omega
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

/-- The normalization `(u v^i, v^j)` of `(u, v)` with respect to a finite deterministic automaton
`da` (`main.tex:269`). -/
noncomputable def daNormalize [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) : UpPair Symbol :=
  ⟨p.pre ++ repeatWord p.per (normPrefixIdx da p),
   repeatWord p.per (normPeriodIdx da p),
   repeatWord_ne_nil p.per_ne_nil (normPeriodIdx_pos da p)⟩

/-- The prefix of `daNormalize da p` is `u v^i` where `i = normPrefixIdx da p`. -/
theorem daNormalize_pre [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    (daNormalize da p).pre = p.pre ++ repeatWord p.per (normPrefixIdx da p) := by rfl

/-- The period of `daNormalize da p` is `v^j` where `j = normPeriodIdx da p`. -/
theorem daNormalize_per [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    (daNormalize da p).per = repeatWord p.per (normPeriodIdx da p) := by rfl

theorem daNormalize_toOmegaSequence [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    (daNormalize da p).toOmegaSequence = p.toOmegaSequence :=
  p.toOmegaSequence_shift_repeat (normPrefixIdx da p) (normPeriodIdx_pos da p)

theorem daNormalize_loop [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    da.mtr da.start (daNormalize da p).pre =
      da.mtr da.start ((daNormalize da p).pre ++ (daNormalize da p).per) := by
  have h := daStepIter_norm_eq da p
  simpa only [daNormalize, daStepIter, List.append_assoc, ← repeatWord_add] using h

theorem daNormalize_mtr_per [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    da.mtr (da.mtr da.start (daNormalize da p).pre) (daNormalize da p).per =
      da.mtr da.start (daNormalize da p).pre := by
  rw [← FLTS.mtr_append_eq]
  exact (daNormalize_loop da p).symm

/-- A pair `(x, y)` is its own normalization w.r.t. `da` iff `da(x) = da(x y)`. -/
theorem daNormalize_eq_self_iff [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    daNormalize da p = p ↔ da.mtr da.start p.pre = da.mtr da.start (p.pre ++ p.per) := by
  constructor
  · intro h
    have hloop := daNormalize_loop da p
    rwa [h] at hloop
  · intro hloop
    have hstep : daStepIter da p 0 = daStepIter da p (0 + 1) := by
      simpa [daStepIter] using hloop
    obtain ⟨hi, hj⟩ := (daStepIter_eq_iff_norm da p le_rfl).mp hstep
    have hi0 : normPrefixIdx da p = 0 := Nat.eq_zero_of_le_zero hi
    have hj1 : normPeriodIdx da p = 1 :=
      Nat.le_antisymm (Nat.le_of_dvd Nat.zero_lt_one hj) (normPeriodIdx_pos da p)
    ext <;> simp [daNormalize, hi0, hj1]

/-- Normalization is idempotent: `daNormalize da (daNormalize da p) = daNormalize da p`. -/
theorem daNormalize_idem [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) :
    daNormalize da (daNormalize da p) = daNormalize da p :=
  (daNormalize_eq_self_iff da (daNormalize da p)).mpr (daNormalize_loop da p)

/-- Uniqueness of `(normPrefixIdx, normPeriodIdx)` given the rho characterization. -/
theorem norm_indices_eq_of_iff [Finite Q] (da : DA Q Symbol) (p : UpPair Symbol) {i j : ℕ}
    (hj : 1 ≤ j)
    (hiff : ∀ a b, 1 ≤ b → (daStepIter da p a = daStepIter da p (a + b) ↔ i ≤ a ∧ j ∣ b)) :
    normPrefixIdx da p = i ∧ normPeriodIdx da p = j := by
  have h1 : daStepIter da p i = daStepIter da p (i + j) := (hiff i j hj).mpr ⟨le_rfl, dvd_refl j⟩
  have h2 := (daStepIter_eq_iff_norm da p hj).mp h1
  have h3 := (hiff (normPrefixIdx da p) (normPeriodIdx da p) (normPeriodIdx_pos da p)).mp
    (daStepIter_norm_eq da p)
  exact ⟨Nat.le_antisymm h2.1 h3.1, Nat.dvd_antisymm h2.2 h3.2⟩

end Normalization

/-! ### Families of DFAs (Definition 1, `main.tex:266-275`) -/

/-- A *family of DFAs* (FDFA) `F = (Q, P)` over alphabet `Symbol` consists of a deterministic
leading automaton `Q` and a progress DFA `P_q` for each state `q` of `Q` (`main.tex:268`). -/
structure FDFA (Q : Type*) (P : Q → Type*) (Symbol : Type*) where
  /-- The deterministic leading automaton `Q` (without accepting states). -/
  leading : DA Q Symbol
  /-- The family of progress DFAs `P_q`, one for each state `q : Q`. -/
  progress : (q : Q) → DA.FinAcc (P q) Symbol

namespace FDFA

variable {Q Symbol : Type*} {P : Q → Type*}

/-- Acceptance of an ultimately periodic pair `(u, v)` by an FDFA `F`: normalize `(u, v)` to
`(x, y)` w.r.t. `F.leading`, let `q = F.leading(x)`, and check whether `F.progress q` accepts `y`
(`main.tex:270`). -/
def Accepts [Finite Q] (F : FDFA Q P Symbol) (p : UpPair Symbol) : Prop :=
  let xy := daNormalize F.leading p
  Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start xy.pre)) xy.per

theorem accepts_iff [Finite Q] (F : FDFA Q P Symbol) (p : UpPair Symbol) :
    F.Accepts p ↔
      Acceptor.Accepts
        (F.progress (F.leading.mtr F.leading.start (daNormalize F.leading p).pre))
        (daNormalize F.leading p).per := Iff.rfl

/-- The language `⟦F⟧ ⊆ Σ* × Σ+` of pairs accepted by `F` (`main.tex:271`). -/
def language [Finite Q] (F : FDFA Q P Symbol) : Set (UpPair Symbol) :=
  {p | F.Accepts p}

theorem mem_language [Finite Q] (F : FDFA Q P Symbol) (p : UpPair Symbol) :
    p ∈ F.language ↔ F.Accepts p := Iff.rfl

/-- Acceptance of a self-normalized pair `(x, y)` with `Q(x) = Q(x y)` reduces directly to
`P_{Q(x)}` accepting `y`. -/
theorem accepts_of_loop [Finite Q] (F : FDFA Q P Symbol) (p : UpPair Symbol)
    (hloop : F.leading.mtr F.leading.start p.pre =
      F.leading.mtr F.leading.start (p.pre ++ p.per)) :
    F.Accepts p ↔ Acceptor.Accepts (F.progress (F.leading.mtr F.leading.start p.pre)) p.per := by
  have hnorm : daNormalize F.leading p = p := (daNormalize_eq_self_iff F.leading p).mpr hloop
  unfold Accepts
  rw [hnorm]

/-- The size `|F| = (|Q|, max_{q ∈ Q} |P_q|)` of a finite FDFA (`main.tex:272`). -/
def size [Fintype Q] [∀ q, Fintype (P q)] (_F : FDFA Q P Symbol) : ℕ × ℕ :=
  (Fintype.card Q, Finset.univ.sup fun q => Fintype.card (P q))

theorem size_eq [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    F.size = (Fintype.card Q, Finset.univ.sup fun q => Fintype.card (P q)) := by rfl

theorem size_fst [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    F.size.1 = Fintype.card Q := by rfl

theorem size_snd [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) :
    F.size.2 = Finset.univ.sup fun q => Fintype.card (P q) := by rfl

/-- An FDFA `F` is *saturated* if any two pairs representing the same ultimately periodic word
are either both accepted or both rejected by `F` (`main.tex:273`). -/
def IsSaturated [Finite Q] (F : FDFA Q P Symbol) : Prop :=
  ∀ p₁ p₂ : UpPair Symbol, p₁.toOmegaSequence = p₂.toOmegaSequence →
    (p₁ ∈ F.language ↔ p₂ ∈ F.language)

theorem isSaturated_iff [Finite Q] (F : FDFA Q P Symbol) :
    F.IsSaturated ↔
      ∀ p₁ p₂ : UpPair Symbol, p₁.toOmegaSequence = p₂.toOmegaSequence →
        (p₁ ∈ F.language ↔ p₂ ∈ F.language) := Iff.rfl

theorem IsSaturated.mem_iff [Finite Q] {F : FDFA Q P Symbol} (h : F.IsSaturated)
    {p₁ p₂ : UpPair Symbol} (heq : p₁.toOmegaSequence = p₂.toOmegaSequence) :
    p₁ ∈ F.language ↔ p₂ ∈ F.language :=
  h p₁ p₂ heq

end FDFA

/-! ### Characterization of $\omega$-languages (Definition 2, `main.tex:506-508`) -/

/-- A language `L ⊆ Σ* × Σ+` *characterizes* an $\omega$-language `L' ⊆ Σ^ω` (`L ≡ L'`) if for
every pair `(u, v) ∈ Σ* × Σ+`, `(u, v) ∈ L ↔ u v^ω ∈ L'` (`main.tex:507`). -/
def Characterizes {Symbol : Type*} (L : Set (UpPair Symbol)) (L' : ωLanguage Symbol) : Prop :=
  ∀ p : UpPair Symbol, p ∈ L ↔ p.toOmegaSequence ∈ L'

theorem characterizes_iff {Symbol : Type*} (L : Set (UpPair Symbol)) (L' : ωLanguage Symbol) :
    Characterizes L L' ↔ ∀ p : UpPair Symbol, p ∈ L ↔ p.toOmegaSequence ∈ L' := Iff.rfl

theorem Characterizes.mem_iff {Symbol : Type*} {L : Set (UpPair Symbol)} {L' : ωLanguage Symbol}
    (h : Characterizes L L') (p : UpPair Symbol) :
    p ∈ L ↔ p.toOmegaSequence ∈ L' :=
  h p

/-- Any FDFA whose language characterizes some $\omega$-language is automatically saturated. -/
theorem FDFA.isSaturated_of_characterizes {Q Symbol : Type*} {P : Q → Type*} [Finite Q]
    {F : FDFA Q P Symbol} {L' : ωLanguage Symbol} (h : Characterizes F.language L') :
    F.IsSaturated := by
  intro p₁ p₂ heq
  rw [h p₁, h p₂, heq]

/-- Two characterized $\omega$-languages agree on all ultimately periodic words. -/
theorem Characterizes.eq_on_upPair {Symbol : Type*} {L : Set (UpPair Symbol)}
    {L₁ L₂ : ωLanguage Symbol}
    (h₁ : Characterizes L L₁) (h₂ : Characterizes L L₂) (p : UpPair Symbol) :
    p.toOmegaSequence ∈ L₁ ↔ p.toOmegaSequence ∈ L₂ :=
  (h₁ p).symm.trans (h₂ p)

/-! ### Concrete Examples from Figure 1 (`main.tex:278-358`) -/

/-- The unsaturated FDFA `U` from Figure 1 (left, `main.tex:278-317`) over alphabet `Bool`
(`false = a`, `true = b`), with leading states `Bool` (`false = l`, `true = r`). -/
def figUnsaturatedFDFA : FDFA Bool (fun q => if q then Bool else Unit) Bool where
  leading :=
    { tr := fun q σ => match q, σ with
        | false, true => false
        | false, false => true
        | true, _ => false
      start := false }
  progress
    | false =>
      { tr := fun _ _ => ()
        start := ()
        accept := {()} }
    | true =>
      { tr := fun p σ => match p, σ with
          | false, false => false
          | false, true => true
          | true, _ => true
        start := false
        accept := {true} }

/-- Verification of Figure 1 (left, `main.tex:278-279`): `figUnsaturatedFDFA` accepts `(b, a)`
and rejects `(ba, aa)`, so it is not saturated. -/
theorem not_isSaturated_figUnsaturatedFDFA : ¬ figUnsaturatedFDFA.IsSaturated := by
  intro hsat
  let p₁ : UpPair Bool := ⟨[true], [false], by simp⟩
  let p₂ : UpPair Bool := ⟨[true, false], [false, false], by simp⟩
  have heq : p₁.toOmegaSequence = p₂.toOmegaSequence := by
    ext k
    rcases k with _ | _ | k
    · simp [p₁, p₂, UpPair.toOmegaSequence]
    · simp [p₁, p₂, UpPair.toOmegaSequence]
    · simp only [p₁, p₂, UpPair.toOmegaSequence, ωSequence.get_fun, List.length_cons,
        List.length_nil]
      have h1 : ¬(k + 2 < 1) := by omega
      have h2 : ¬(k + 2 < 2) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      rcases hmod with hm | hm <;> simp [hm]
  have hp₁_norm :
      daNormalize figUnsaturatedFDFA.leading p₁ = ⟨[true], [false, false], by simp⟩ := by
    have h0 : daStepIter figUnsaturatedFDFA.leading p₁ 0 = false := by
      rfl
    have h1 : daStepIter figUnsaturatedFDFA.leading p₁ 1 = true := by
      rfl
    have h2 : daStepIter figUnsaturatedFDFA.leading p₁ 2 = false := by
      rfl
    have hi0 : normPrefixIdx figUnsaturatedFDFA.leading p₁ = 0 :=
      Nat.eq_zero_of_le_zero (normPrefixIdx_le figUnsaturatedFDFA.leading p₁ (j := 2) (by omega)
        (by rw [h0, h2]))
    have hj_le : normPeriodIdx figUnsaturatedFDFA.leading p₁ ≤ 2 :=
      normPeriodIdx_le figUnsaturatedFDFA.leading p₁ (i := 0) (j := 2) (by omega) (by rw [h0, h2])
    have hj_ne1 : normPeriodIdx figUnsaturatedFDFA.leading p₁ ≠ 1 := by
      intro h
      have hloop := daStepIter_norm_eq figUnsaturatedFDFA.leading p₁
      rw [hi0, h, h0, h1] at hloop
      exact Bool.noConfusion hloop
    have hj_pos := normPeriodIdx_pos figUnsaturatedFDFA.leading p₁
    have hj2 : normPeriodIdx figUnsaturatedFDFA.leading p₁ = 2 := by omega
    ext <;> simp [daNormalize, hi0, hj2, p₁, repeatWord]
  have hp₁_acc : p₁ ∈ figUnsaturatedFDFA.language := by
    rw [FDFA.mem_language, FDFA.Accepts, hp₁_norm]
    exact Set.mem_singleton ()
  have hp₂_loop : figUnsaturatedFDFA.leading.mtr figUnsaturatedFDFA.leading.start p₂.pre =
      figUnsaturatedFDFA.leading.mtr figUnsaturatedFDFA.leading.start (p₂.pre ++ p₂.per) := by
    rfl
  have hp₂_nacc : p₂ ∉ figUnsaturatedFDFA.language := by
    rw [FDFA.mem_language, figUnsaturatedFDFA.accepts_of_loop p₂ hp₂_loop]
    change (figUnsaturatedFDFA.progress true).mtr false [false, false] ∉ ({true} : Set Bool)
    simp [figUnsaturatedFDFA, FLTS.mtr]
  exact hp₂_nacc ((hsat p₁ p₂ heq).mp hp₁_acc)

/-- The saturated FDFA `S` from Figure 1 (right, `main.tex:281-351`) over alphabet `Bool`
(`false = a`, `true = b`), characterizing `(a + b)*(a^ω + b^ω)`. -/
def figSaturatedFDFA : FDFA Bool (fun _ => Bool) Bool where
  leading :=
    { tr := fun _ σ => σ
      start := false }
  progress
    | false =>
      { tr := fun p σ => if p = false ∧ σ = false then false else true
        start := false
        accept := {false} }
    | true =>
      { tr := fun p σ => if p = false ∧ σ = true then false else true
        start := false
        accept := {false} }

private theorem figSaturatedFDFA_mtr_leading (q : Bool) (w : List Bool) (hw : w ≠ []) :
    figSaturatedFDFA.leading.mtr q w = w.getLast hw := by
  induction w generalizing q with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil => simp [figSaturatedFDFA, FLTS.mtr]
    | cons b t' =>
      change figSaturatedFDFA.leading.mtr (figSaturatedFDFA.leading.tr q a) (b :: t') = _
      rw [ih (figSaturatedFDFA.leading.tr q a) (List.cons_ne_nil b t')]
      rfl

private theorem figSaturatedFDFA_progress_accepts (q : Bool) (w : List Bool) :
    Acceptor.Accepts (figSaturatedFDFA.progress q) w ↔ ∀ a ∈ w, a = q := by
  have hfold : ∀ (s : Bool) (l : List Bool),
      (figSaturatedFDFA.progress q).mtr s l = false ↔ s = false ∧ ∀ a ∈ l, a = q := by
    intro s l
    induction l generalizing s with
    | nil => simp [FLTS.mtr_nil_eq]
    | cons a t ih =>
      change (figSaturatedFDFA.progress q).mtr ((figSaturatedFDFA.progress q).tr s a) t = false ↔ _
      rw [ih]
      cases q <;> cases s <;> cases a <;> simp [figSaturatedFDFA]
  cases q <;> simpa [Acceptor.Accepts, figSaturatedFDFA] using hfold false w

/-- Figure 1 (right, `main.tex:281`): `figSaturatedFDFA` characterizes the $\omega$-language
`(a + b)*(a^ω + b^ω)` of words eventually constant, and is therefore saturated. -/
theorem characterizes_figSaturatedFDFA :
    Characterizes figSaturatedFDFA.language
      (ωLanguage.ofSet {w : ωSequence Bool | ∃ b : Bool, ∀ᶠ k in atTop, w k = b}) := by
  intro p
  set xy := daNormalize figSaturatedFDFA.leading p
  have hloop := daNormalize_loop figSaturatedFDFA.leading p
  have hxy_ne : xy.pre ++ xy.per ≠ [] := List.append_ne_nil_of_right_ne_nil _ xy.per_ne_nil
  have hq_eq : figSaturatedFDFA.leading.mtr figSaturatedFDFA.leading.start xy.pre =
      xy.per.getLast xy.per_ne_nil := by
    rw [hloop, figSaturatedFDFA_mtr_leading _ _ hxy_ne,
      List.getLast_append_of_ne_nil _ xy.per_ne_nil]
  rw [FDFA.mem_language, FDFA.Accepts, hq_eq, figSaturatedFDFA_progress_accepts]
  rw [show p.toOmegaSequence = xy.toOmegaSequence from
    (daNormalize_toOmegaSequence figSaturatedFDFA.leading p).symm]
  change (∀ a ∈ xy.per, a = xy.per.getLast xy.per_ne_nil) ↔
    ∃ b : Bool, ∀ᶠ k in atTop, xy.toOmegaSequence k = b
  constructor
  · intro hall
    refine ⟨xy.per.getLast xy.per_ne_nil,
      Filter.eventually_atTop.mpr ⟨xy.pre.length, fun k hk => ?_⟩⟩
    rw [xy.toOmegaSequence_ge hk]
    exact hall _ (List.getElem_mem _)
  · rintro ⟨b, hb⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    have hconst : ∀ a ∈ xy.per, a = b := by
      intro a ha
      have hinf : a ∈ xy.toOmegaSequence.infOcc := (xy.infOcc_toOmegaSequence).symm ▸ ha
      obtain ⟨k, hk, hka⟩ := Filter.frequently_atTop.mp hinf N
      exact hka.symm.trans (hN k hk)
    have hlast : xy.per.getLast xy.per_ne_nil = b := hconst _ (List.getLast_mem xy.per_ne_nil)
    intro a ha
    rw [hlast]
    exact hconst a ha

/-- `figSaturatedFDFA` is saturated (non-vacuity witness for saturated FDFAs). -/
theorem isSaturated_figSaturatedFDFA : figSaturatedFDFA.IsSaturated :=
  FDFA.isSaturated_of_characterizes characterizes_figSaturatedFDFA

end Papers.arxiv_1612_08154
