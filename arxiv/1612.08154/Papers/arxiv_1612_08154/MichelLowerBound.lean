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

public import Papers.arxiv_1612_08154.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorial.Basic
import Papers.arxiv_1612_08154.BooleanOps
import Papers.arxiv_1612_08154.Translations
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Michel's $2^{\Omega(n \log n)}$ Lower Bound for NBA-to-FDFA Translation

This file formalizes Theorem 8 of Angluin, Boker, and Fisman (`arXiv:1612.08154`): there is a
family of nondeterministic Büchi automata `michelNBA n` of exact size `n` such that every
saturated FDFA characterizing `ωAcceptor.language (michelNBA n)` has size `(m, k)` satisfying
`((n - 2) / 2)! ≤ 3 * (max m k) ^ 5` and, for all `n ≥ 16`,
`2 ^ (n * Nat.log 2 n / 200) ≤ max m k`.

We prove Michel's complementation lower bound directly from scratch under standard Lean axioms,
then combine it with constant-size FDFA complementation (`FDFA.compl`, Theorem 1) and the
polynomial saturated-FDFA-to-NBA translation (`fdfaToNBA`, Theorem 9).

## Main definitions

- `Papers.arxiv_1612_08154.michelNBA`: the `n`-state Michel NBA over `Fin ((n - 2) / 2 + 1)`.

## Main results

- `Papers.arxiv_1612_08154.card_michelNBA`: `michelNBA n` has exact state count `n`.
- `Papers.arxiv_1612_08154.card_nba_compl_michel_ge`: any NBA agreeing with the complement of
  `michelNBA n` on ultimately periodic words has at least `((n - 2) / 2)!` states.
- `Papers.arxiv_1612_08154.fdfa_michel_factorial_lower_bound`: Theorem 8 (exact factorial bound).
- `Papers.arxiv_1612_08154.fdfa_michel_lower_bound`: Theorem 8 ($2^{\Omega(n \log n)}$ bound).
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata

public section

/-- The parameter `m = (n - 2) / 2` used in the `n`-state Michel NBA. -/
public def michelParam (n : ℕ) : ℕ := (n - 2) / 2

/-- Transition relation for the `n`-state Michel NBA over `Fin (michelParam n + 1)`.
Active states are `0` (init), `1 .. m` (seeking letter `a`), `m + 1` (accepting), and
`m + 2 .. 2 * m + 1` (waiting for `#` to seek letter `b`), with `Fin.last m` serving as `#`. -/
public def michelTr (n : ℕ) (q : Fin n) (x : Fin (michelParam n + 1)) (q' : Fin n) : Prop :=
  let m := michelParam n
  2 * m + 2 ≤ n ∧
  ((q.val = 0 ∧
      (q'.val = 0 ∨ (x = Fin.last m ∧ 1 ≤ q'.val ∧ q'.val ≤ m))) ∨
   (1 ≤ q.val ∧ q.val ≤ m ∧
      ((x ≠ Fin.last m ∧ q' = q) ∨ (x.val = q.val - 1 ∧ q'.val = m + 1))) ∨
   (q.val = m + 1 ∧
      ((x ≠ Fin.last m ∧ q' = q) ∨ (x ≠ Fin.last m ∧ q'.val = m + 2 + x.val))) ∨
   (m + 2 ≤ q.val ∧ q.val < 2 * m + 2 ∧
      (q' = q ∨ (x = Fin.last m ∧ q'.val = 1 + (q.val - (m + 2))))))

/-- The `n`-state Michel nondeterministic Büchi automaton over `Fin (michelParam n + 1)`.
Its state type is `Fin n`, so its state count is literally `n` for every `n : ℕ`. -/
public def michelNBA (n : ℕ) : NA.Buchi (Fin n) (Fin (michelParam n + 1)) where
  Tr := michelTr n
  start := { q | q.val = 0 }
  accept := { q | q.val = michelParam n + 1 }

/-- The state space of `michelNBA n` has exact cardinality `n`. -/
public theorem card_michelNBA (n : ℕ) : Fintype.card (Fin n) = n :=
  Fintype.card_fin n

/-- The permutation block word `[π 0, π 1, ..., π (m - 1), #]` of length `m + 1`. -/
private def permWord {m : ℕ} (π : Equiv.Perm (Fin m)) : List (Fin (m + 1)) :=
  (List.finRange m).map (fun i => (π i).castSucc) ++ [Fin.last m]

private theorem permWord_length {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permWord π).length = m + 1 := by
  simp [permWord]

private theorem permWord_ne_nil {m : ℕ} (π : Equiv.Perm (Fin m)) : permWord π ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [permWord] at this

private theorem permWord_getElem_lt {m : ℕ} (π : Equiv.Perm (Fin m)) {j : ℕ} (hj : j < m) :
    (permWord π)[j]'(by rw [permWord_length]; omega) = (π ⟨j, hj⟩).castSucc := by
  simp only [permWord]
  rw [List.getElem_append_left (by simp [hj]), List.getElem_map, List.getElem_finRange]
  rfl

private theorem permWord_getElem_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permWord π)[m]'(by rw [permWord_length]; omega) = Fin.last m := by
  simp [permWord]

private theorem permWord_getElem_ne_last {m : ℕ} (π : Equiv.Perm (Fin m)) {j : ℕ} (hj : j < m) :
    (permWord π)[j]'(by rw [permWord_length]; omega) ≠ Fin.last m := by
  rw [permWord_getElem_lt π hj]
  exact Fin.castSucc_ne_last _

/-- `UpPair` for the periodic $\omega$-word `(permWord π)^ω`. -/
private def permUpPair {m : ℕ} (π : Equiv.Perm (Fin m)) : UpPair (Fin (m + 1)) :=
  UpPair.mk [] (permWord π) (permWord_ne_nil π)

/-- Periodic $\omega$-word `(permWord π)^ω`. -/
private def permOmega {m : ℕ} (π : Equiv.Perm (Fin m)) : ωSequence (Fin (m + 1)) :=
  (permUpPair π).toOmegaSequence

private theorem permOmega_apply_lt {m : ℕ} (π : Equiv.Perm (Fin m)) (k j : ℕ) (hj : j < m) :
    permOmega π (k * (m + 1) + j) = (π ⟨j, hj⟩).castSucc := by
  rw [permOmega, permUpPair, UpPair.toOmegaSequence_ge _ (Nat.zero_le _)]
  simp only [List.length_nil, Nat.sub_zero]
  have hlen : 0 < (permWord π).length := by rw [permWord_length]; omega
  have hmod : (k * (m + 1) + j) % (permWord π).length = j := by
    rw [permWord_length]
    have : (k * (m + 1) + j) % (m + 1) = j % (m + 1) := by
      rw [Nat.mul_add_mod_self_right]
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hget : (permWord π)[(k * (m + 1) + j) % (permWord π).length]'(Nat.mod_lt _ hlen) =
      (permWord π)[j]'(by rw [permWord_length]; omega) := by
    congr 1
  rw [hget, permWord_getElem_lt π hj]

private theorem permOmega_apply_last {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) :
    permOmega π (k * (m + 1) + m) = Fin.last m := by
  rw [permOmega, permUpPair, UpPair.toOmegaSequence_ge _ (Nat.zero_le _)]
  simp only [List.length_nil, Nat.sub_zero]
  have hlen : 0 < (permWord π).length := by rw [permWord_length]; omega
  have hmod : (k * (m + 1) + m) % (permWord π).length = m := by
    rw [permWord_length]
    have : (k * (m + 1) + m) % (m + 1) = m % (m + 1) := by
      rw [Nat.mul_add_mod_self_right]
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hget : (permWord π)[(k * (m + 1) + m) % (permWord π).length]'(Nat.mod_lt _ hlen) =
      (permWord π)[m]'(by rw [permWord_length]; omega) := by
    congr 1
  rw [hget, permWord_getElem_last π]

/-- Helper: from `stSeen` (`val = m + 1`) at time `k * (m + 1) + j` (`j ≤ m`), a valid run on
`permOmega π` must leave `stSeen` at some offset `j₂` with `j ≤ j₂ < m` into
`to_next (π ⟨j₂, _⟩)`. -/
private theorem michel_leave_seen {n : ℕ} (π : Equiv.Perm (Fin (michelParam n)))
    {r : ωSequence (Fin n)} (hrun : (michelNBA n).Run (permOmega π) r)
    {k j : ℕ} (hj : j ≤ michelParam n)
    (hseen : (r (k * (michelParam n + 1) + j)).val = michelParam n + 1) :
    ∃ j₂ : ℕ, j ≤ j₂ ∧ ∃ hj₂ : j₂ < michelParam n,
      (r (k * (michelParam n + 1) + j₂ + 1)).val =
        michelParam n + 2 + (π ⟨j₂, hj₂⟩).val := by
  let m := michelParam n
  suffices ∀ d : ℕ, ∀ j ≤ m, m - j = d →
      (r (k * (m + 1) + j)).val = m + 1 →
      ∃ j₂, j ≤ j₂ ∧ ∃ hj₂ : j₂ < m,
        (r (k * (m + 1) + j₂ + 1)).val = m + 2 + (π ⟨j₂, hj₂⟩).val by
    exact this (m - j) j hj rfl hseen
  intro d
  induction d with
  | zero =>
    intro j hj hdj hst
    have hjm : j = m := by omega
    subst hjm
    have htr := hrun.trans (k * (m + 1) + m)
    rw [permOmega_apply_last π k] at htr
    simp only [michelNBA, michelTr] at htr
    rcases htr with ⟨_, h0 | h1 | h2 | h3⟩
    · omega
    · omega
    · rcases h2 with ⟨_, ⟨hne, _⟩ | ⟨hne, _⟩⟩ <;> exact absurd rfl hne
    · omega
  | succ d ih =>
    intro j hj hdj hst
    have hlt : j < m := by omega
    have htr := hrun.trans (k * (m + 1) + j)
    rw [permOmega_apply_lt π k j hlt] at htr
    simp only [michelNBA, michelTr] at htr
    rcases htr with ⟨_, h0 | h1 | h2 | h3⟩
    · omega
    · omega
    · rcases h2 with ⟨_, ⟨_, hstay⟩ | ⟨_, hgo⟩⟩
      · have hst' : (r (k * (m + 1) + (j + 1))).val = m + 1 := by
          have : k * (m + 1) + (j + 1) = k * (m + 1) + j + 1 := by omega
          rw [this, hstay, hst]
        obtain ⟨j₂, hle, hj₂, heq⟩ := ih (j + 1) (by omega) (by omega) hst'
        exact ⟨j₂, by omega, hj₂, heq⟩
      · refine ⟨j, le_rfl, hlt, ?_⟩
        simpa using hgo
    · omega

/-- Helper: from `to_next b` at some time `t`, if `r` eventually visits `stSeen`, then there is
a block `k'` at whose start `r (k' * (m + 1))` is `seek b` (`val = 1 + b`). -/
private theorem michel_to_next_reaches_seek {n : ℕ} (π : Equiv.Perm (Fin (michelParam n)))
    {r : ωSequence (Fin n)} (hrun : (michelNBA n).Run (permOmega π) r)
    {t t' : ℕ} (htt' : t ≤ t') {b : Fin (michelParam n)}
    (ht : (r t).val = michelParam n + 2 + b.val)
    (ht' : (r t').val = michelParam n + 1) :
    ∃ k' : ℕ, t < k' * (michelParam n + 1) ∧
      (r (k' * (michelParam n + 1))).val = 1 + b.val := by
  let m := michelParam n
  suffices ∀ d : ℕ, ∀ t : ℕ, t + d = t' →
      (r t).val = m + 2 + b.val →
      ∃ k' : ℕ, t < k' * (m + 1) ∧ (r (k' * (m + 1))).val = 1 + b.val by
    exact this (t' - t) t (by omega) ht
  intro d
  induction d with
  | zero =>
    intro t htd hst
    have hteq : t = t' := by omega
    subst hteq
    omega
  | succ d ih =>
    intro t htd hst
    have htr := hrun.trans t
    simp only [michelNBA, michelTr] at htr
    rcases htr with ⟨_, h0 | h1 | h2 | h3⟩
    · omega
    · omega
    · omega
    · rcases h3 with ⟨_, _, hstay | ⟨hhash, hseek⟩⟩
      · have hst' : (r (t + 1)).val = m + 2 + b.val := by rw [hstay, hst]
        obtain ⟨k', hk', heq⟩ := ih (t + 1) (by omega) hst'
        exact ⟨k', by omega, heq⟩
      · have hrem : t % (m + 1) = m := by
          by_contra hne
          have hlt : t % (m + 1) < m := by
            have := Nat.mod_lt t (by omega : 0 < m + 1); omega
          have hdiv : t = (t / (m + 1)) * (m + 1) + t % (m + 1) := by
            have := Nat.div_add_mod t (m + 1); linarith
          have hval : permOmega π t = (π ⟨t % (m + 1), hlt⟩).castSucc := by
            conv_lhs => rw [hdiv]
            exact permOmega_apply_lt π (t / (m + 1)) (t % (m + 1)) hlt
          rw [hval] at hhash
          exact Fin.castSucc_ne_last _ hhash
        refine ⟨t / (m + 1) + 1, ?_, ?_⟩
        · have := Nat.div_add_mod t (m + 1); nlinarith
        · have heq : (t / (m + 1) + 1) * (m + 1) = t + 1 := by
            have := Nat.div_add_mod t (m + 1); linarith
          rw [heq, hseek, hst]
          omega

/-- Helper: from `seek b` at block start `k * (m + 1)`, a valid run on `permOmega π` must enter
`stSeen` at `k * (m + 1) + (π.symm b).val + 1`. -/
private theorem michel_seek_reaches_seen {n : ℕ} (π : Equiv.Perm (Fin (michelParam n)))
    {r : ωSequence (Fin n)} (hrun : (michelNBA n).Run (permOmega π) r)
    {k : ℕ} {b : Fin (michelParam n)}
    (hseek : (r (k * (michelParam n + 1))).val = 1 + b.val) :
    (r (k * (michelParam n + 1) + (π.symm b).val + 1)).val = michelParam n + 1 := by
  let m := michelParam n
  have hstay : ∀ j ≤ (π.symm b).val, (r (k * (m + 1) + j)).val = 1 + b.val := by
    intro j
    induction j with
    | zero => intro _; simpa using hseek
    | succ j ih =>
      intro hj
      have hjlt : j < m := lt_of_lt_of_le (by omega) (le_of_lt (π.symm b).isLt)
      have hprev := ih (by omega)
      have htr := hrun.trans (k * (m + 1) + j)
      rw [permOmega_apply_lt π k j hjlt] at htr
      simp only [michelNBA, michelTr] at htr
      rcases htr with ⟨_, h0 | h1 | h2 | h3⟩
      · omega
      · rcases h1 with ⟨_, _, ⟨_, hst⟩ | ⟨hxeq, _⟩⟩
        · have : k * (m + 1) + (j + 1) = k * (m + 1) + j + 1 := by omega
          rw [this, hst, hprev]
        · exfalso
          have hpb : π ⟨j, hjlt⟩ = b := by
            apply Fin.ext
            simpa [hprev] using hxeq
          have : (⟨j, hjlt⟩ : Fin m) = π.symm b := by
            rw [← hpb, Equiv.symm_apply_apply]
          have : j = (π.symm b).val := congrArg Fin.val this
          omega
      · omega
      · omega
  set p := (π.symm b).val
  have hp_lt : p < m := (π.symm b).isLt
  have htr_p := hrun.trans (k * (m + 1) + p)
  rw [permOmega_apply_lt π k p hp_lt] at htr_p
  have hat_p := hstay p le_rfl
  simp only [michelNBA, michelTr] at htr_p
  rcases htr_p with ⟨_, h0 | h1 | h2 | h3⟩
  · omega
  · rcases h1 with ⟨_, _, ⟨_, hstay_p⟩ | ⟨_, hgo⟩⟩
    · exfalso
      have hstay_after : ∀ j, p + 1 ≤ j → j ≤ m → (r (k * (m + 1) + j)).val = 1 + b.val := by
        intro j hlo hhi
        induction j with
        | zero => omega
        | succ j ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : p < j + 1)) with rfl | hgt
          · rw [show k * (m + 1) + (p + 1) = k * (m + 1) + p + 1 by omega, hstay_p, hat_p]
          · have hjlt : j < m := by omega
            have hprev := ih (by omega) (by omega)
            have htr := hrun.trans (k * (m + 1) + j)
            rw [permOmega_apply_lt π k j hjlt] at htr
            simp only [michelNBA, michelTr] at htr
            rcases htr with ⟨_, h0' | h1' | h2' | h3'⟩
            · omega
            · rcases h1' with ⟨_, _, ⟨_, hst⟩ | ⟨hxeq, _⟩⟩
              · rw [show k * (m + 1) + (j + 1) = k * (m + 1) + j + 1 by omega, hst, hprev]
              · exfalso
                have hpb : π ⟨j, hjlt⟩ = b := by
                  apply Fin.ext; simpa [hprev] using hxeq
                have : (⟨j, hjlt⟩ : Fin m) = π.symm b := by
                  rw [← hpb, Equiv.symm_apply_apply]
                have : j = p := congrArg Fin.val this
                omega
            · omega
            · omega
      have hat_m := hstay_after m (by omega) le_rfl
      have htr_m := hrun.trans (k * (m + 1) + m)
      rw [permOmega_apply_last π k] at htr_m
      simp only [michelNBA, michelTr] at htr_m
      rcases htr_m with ⟨_, h0' | h1' | h2' | h3'⟩
      · omega
      · rcases h1' with ⟨_, _, ⟨hne, _⟩ | ⟨hxeq, _⟩⟩
        · exact hne rfl
        · simp [Fin.last] at hxeq; omega
      · omega
      · omega
    · exact hgo
  · omega
  · omega

/-- Every periodic permutation word `(permWord π)^ω` is rejected by `michelNBA n`. -/
private theorem not_accepts_permOmega (n : ℕ) (π : Equiv.Perm (Fin (michelParam n))) :
    ¬ ωAcceptor.Accepts (michelNBA n) (permOmega π) := by
  let m := michelParam n
  rintro ⟨r, hrun, hfreq⟩
  rw [Filter.frequently_atTop] at hfreq
  -- First find any accepting time `t₀`
  obtain ⟨t₀, _, ht₀⟩ := hfreq 0
  have ht₀_val : (r t₀).val = m + 1 := ht₀
  -- Step function: given `(t, b)` with `(r t).val = m + 1` and `t = k * (m + 1) + j`,
  -- we reach `seek b'` at some block start, and then strictly increase `(π.symm b).val`!
  have hstep : ∀ k : ℕ, ∀ b : Fin m,
      (r (k * (m + 1))).val = 1 + b.val →
      ∃ k' : ℕ, ∃ b' : Fin m, (π.symm b).val < (π.symm b').val ∧
        (r (k' * (m + 1))).val = 1 + b'.val := by
    intro k b hseek
    have hseen := michel_seek_reaches_seen π hrun hseek
    have hle : (π.symm b).val + 1 ≤ m := (π.symm b).isLt
    obtain ⟨j₂, hj₂_ge, hj₂_lt, hnext⟩ :=
      michel_leave_seen π hrun hle (by simpa [Nat.add_assoc] using hseen)
    obtain ⟨t', ht'_ge, ht'_acc⟩ := hfreq (k * (m + 1) + j₂ + 1)
    obtain ⟨k', _, hseek'⟩ :=
      michel_to_next_reaches_seek π hrun ht'_ge (b := π ⟨j₂, hj₂_lt⟩) hnext ht'_acc
    refine ⟨k', π ⟨j₂, hj₂_lt⟩, ?_, hseek'⟩
    rw [Equiv.symm_apply_apply]
    change (π.symm b).val < j₂
    omega
  -- Get an initial `(k₀, b₀)` from `t₀`
  have hdiv : t₀ = (t₀ / (m + 1)) * (m + 1) + t₀ % (m + 1) := by
    have := Nat.div_add_mod t₀ (m + 1); linarith
  have hrem_le : t₀ % (m + 1) ≤ m := by
    have := Nat.mod_lt t₀ (by omega : 0 < m + 1); omega
  obtain ⟨j₀, _, hj₀_lt, hnext₀⟩ :=
    michel_leave_seen π hrun hrem_le (by rw [← hdiv]; exact ht₀_val)
  obtain ⟨t₁, ht₁_ge, ht₁_acc⟩ := hfreq ((t₀ / (m + 1)) * (m + 1) + j₀ + 1)
  obtain ⟨k₀, _, hseek₀⟩ :=
    michel_to_next_reaches_seek π hrun ht₁_ge (b := π ⟨j₀, hj₀_lt⟩) hnext₀ ht₁_acc
  -- By strong descent on `m - (π.symm b).val`, reach a contradiction!
  suffices ∀ d : ℕ, ∀ k : ℕ, ∀ b : Fin m, m - (π.symm b).val ≤ d →
      (r (k * (m + 1))).val ≠ 1 + b.val by
    exact this m k₀ (π ⟨j₀, hj₀_lt⟩) (Nat.sub_le _ _) hseek₀
  intro d
  induction d with
  | zero =>
    intro k b hd
    have := (π.symm b).isLt
    omega
  | succ d ih =>
    intro k b hd hseek
    obtain ⟨k', b', hlt, hseek'⟩ := hstep k b hseek
    exact ih k' b' (by omega) hseek'

/-- Two distinct permutations of `Fin m` invert some pair `(x, y)`. -/
private theorem exists_inverted_pair {m : ℕ} {π σ : Equiv.Perm (Fin m)} (hne : π ≠ σ) :
    ∃ x y : Fin m, (π.symm x).val < (π.symm y).val ∧ (σ.symm y).val < (σ.symm x).val := by
  classical
  have hne_pt : ∃ k : Fin m, π k ≠ σ k := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  let S : Finset (Fin m) := Finset.univ.filter (fun k => π k ≠ σ k)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne_pt
    exact ⟨k, by simp [S, hk]⟩
  let k := S.min' hS
  have hk_mem : k ∈ S := Finset.min'_mem S hS
  have hk_ne : π k ≠ σ k := (Finset.mem_filter.mp hk_mem).2
  have hk_min : ∀ j : Fin m, j < k → π j = σ j := by
    intro j hj
    by_contra hjne
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
    exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
  refine ⟨π k, σ k, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]
    have hne' : k ≠ π.symm (σ k) := by
      intro h
      have := congrArg π h
      rw [Equiv.apply_symm_apply] at this
      exact hk_ne this
    by_contra hle
    have hlt : π.symm (σ k) < k := lt_of_le_of_ne (not_lt.mp hle) hne'.symm
    have heq := hk_min (π.symm (σ k)) hlt
    rw [Equiv.apply_symm_apply] at heq
    exact hne' (σ.injective heq)
  · rw [Equiv.symm_apply_apply]
    have hne' : k ≠ σ.symm (π k) := by
      intro h
      have := congrArg σ h
      rw [Equiv.apply_symm_apply] at this
      exact hk_ne this.symm
    by_contra hle
    have hlt : σ.symm (π k) < k := lt_of_le_of_ne (not_lt.mp hle) hne'.symm
    have heq := hk_min (σ.symm (π k)) hlt
    rw [Equiv.apply_symm_apply] at heq
    exact hne' (π.injective heq.symm)

/-- `UpPair` for `(permWord π)^a ((permWord π)^{dπ} (permWord σ)^{dσ})^ω`. -/
private def mixedUpPair {m : ℕ} (π σ : Equiv.Perm (Fin m)) (a dπ dσ : ℕ)
    (hdπ : 0 < dπ) : UpPair (Fin (m + 1)) :=
  UpPair.mk (repeatWord (permWord π) a)
    (repeatWord (permWord π) dπ ++ repeatWord (permWord σ) dσ)
    (by
      intro h
      have := congrArg List.length h
      simp [length_repeatWord, permWord_length] at this
      omega)

/-- The mixed ultimately periodic word `(permWord π)^a ((permWord π)^{dπ} (permWord σ)^{dσ})^ω`. -/
private def mixedWord {m : ℕ} (π σ : Equiv.Perm (Fin m)) (a dπ dσ : ℕ)
    (hdπ : 0 < dπ) : ωSequence (Fin (m + 1)) :=
  (mixedUpPair π σ a dπ dσ hdπ).toOmegaSequence

/-- Characterizes each block of `mixedWord π σ a dπ dσ hdπ`: for block index `b` and offset
`j ≤ m`, the letter at `b * (m + 1) + j` is `(permWord π)[j]` if `b < a` or
`(b - a) % (dπ + dσ) < dπ`, and `(permWord σ)[j]` otherwise. -/
private theorem mixedWord_apply {m : ℕ} (π σ : Equiv.Perm (Fin m))
    (a dπ dσ : ℕ) (hdπ : 0 < dπ) (b j : ℕ) (hj : j ≤ m) :
    mixedWord π σ a dπ dσ hdπ (b * (m + 1) + j) =
      if b < a ∨ (b - a) % (dπ + dσ) < dπ then
        (permWord π)[j]'(by rw [permWord_length]; omega)
      else
        (permWord σ)[j]'(by rw [permWord_length]; omega) := by
  set u := repeatWord (permWord π) a
  set v := repeatWord (permWord π) dπ ++ repeatWord (permWord σ) dσ
  have hu_len : u.length = a * (m + 1) := by simp [u, length_repeatWord, permWord_length]
  have hv_len : v.length = (dπ + dσ) * (m + 1) := by
    simp only [v, List.length_append, length_repeatWord, permWord_length]
    ring
  have hjm : j < m + 1 := by omega
  by_cases hba : b < a
  · have hlt : b * (m + 1) + j < u.length := by rw [hu_len]; nlinarith
    simp only [hba, true_or, ↓reduceIte]
    rw [mixedWord, mixedUpPair, UpPair.toOmegaSequence_lt _ hlt,
      getElem_repeatWord (permWord_ne_nil π)]
    congr 1
    rw [permWord_length, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjm]
  · have hge : u.length ≤ b * (m + 1) + j := by rw [hu_len]; nlinarith
    simp only [hba, false_or]
    rw [mixedWord, mixedUpPair, UpPair.toOmegaSequence_ge _ hge]
    have hsub : b * (m + 1) + j - u.length = (b - a) * (m + 1) + j := by
      have hab : a ≤ b := Nat.le_of_not_lt hba
      have h1 : a * (m + 1) + (b - a) * (m + 1) = b * (m + 1) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hab]
      rw [hu_len]; omega
    have hrem : ((b - a) * (m + 1) + j) % v.length =
        ((b - a) % (dπ + dσ)) * (m + 1) + j := by
      rw [hv_len]
      have hdiv := Nat.div_add_mod (b - a) (dπ + dσ)
      have hlt_r : (b - a) % (dπ + dσ) < dπ + dσ := Nat.mod_lt _ (by omega)
      have hrew : (b - a) * (m + 1) + j =
          ((b - a) / (dπ + dσ)) * ((dπ + dσ) * (m + 1)) +
            (((b - a) % (dπ + dσ)) * (m + 1) + j) := by
        have h1 : (b - a) = (dπ + dσ) * ((b - a) / (dπ + dσ)) + (b - a) % (dπ + dσ) := hdiv.symm
        calc (b - a) * (m + 1) + j
            = ((dπ + dσ) * ((b - a) / (dπ + dσ)) + (b - a) % (dπ + dσ)) * (m + 1) + j := by
              rw [← h1]
          _ = ((b - a) / (dπ + dσ)) * ((dπ + dσ) * (m + 1)) +
              (((b - a) % (dπ + dσ)) * (m + 1) + j) := by ring
      rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]
    have hidx : (b * (m + 1) + j - u.length) % v.length =
        ((b - a) % (dπ + dσ)) * (m + 1) + j := by rw [hsub, hrem]
    have hv_pos : 0 < v.length := by rw [hv_len]; nlinarith
    have hget : v[(b * (m + 1) + j - u.length) % v.length]'(Nat.mod_lt _ hv_pos) =
        v[((b - a) % (dπ + dσ)) * (m + 1) + j]'(by
          rw [hv_len]; have := Nat.mod_lt (b - a) (by omega : 0 < dπ + dσ); nlinarith) := by
      congr 1
    change v[(b * (m + 1) + j - u.length) % v.length]'_ = _
    rw [hget]
    by_cases hrem_lt : (b - a) % (dπ + dσ) < dπ
    · simp only [hrem_lt, ↓reduceIte]
      have hlt1 : ((b - a) % (dπ + dσ)) * (m + 1) + j < (repeatWord (permWord π) dπ).length := by
        rw [length_repeatWord, permWord_length]; nlinarith
      rw [List.getElem_append_left hlt1, getElem_repeatWord (permWord_ne_nil π)]
      congr 1
      rw [permWord_length, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjm]
    · simp only [hrem_lt, ↓reduceIte]
      have hge1 : (repeatWord (permWord π) dπ).length ≤ ((b - a) % (dπ + dσ)) * (m + 1) + j := by
        rw [length_repeatWord, permWord_length]; have := Nat.le_of_not_lt hrem_lt; nlinarith
      rw [List.getElem_append_right hge1]
      rw [getElem_repeatWord (permWord_ne_nil σ)]
      congr 1
      rw [length_repeatWord, permWord_length, permWord_length]
      have hge' : dπ ≤ (b - a) % (dπ + dσ) := Nat.le_of_not_lt hrem_lt
      have hsub2 : ((b - a) % (dπ + dσ)) * (m + 1) + j - dπ * (m + 1) =
          ((b - a) % (dπ + dσ) - dπ) * (m + 1) + j := by
        have h1 : dπ * (m + 1) + ((b - a) % (dπ + dσ) - dπ) * (m + 1) =
            ((b - a) % (dπ + dσ)) * (m + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hge']
        omega
      rw [hsub2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjm]

/-- For distinct permutations `π ≠ σ`, `michelNBA n` accepts every mixed word
`(permWord π)^a ((permWord π)^{dπ} (permWord σ)^{dσ})^ω` with `dπ, dσ ≥ 1`. -/
private theorem accepts_mixedWord {n : ℕ} (hn : 2 ≤ n)
    {π σ : Equiv.Perm (Fin (michelParam n))} (hne : π ≠ σ)
    (a dπ dσ : ℕ) (hdπ : 0 < dπ) (hdσ : 0 < dσ) :
    ωAcceptor.Accepts (michelNBA n) (mixedWord π σ a dπ dσ hdπ) := by
  let m := michelParam n
  have h2m : 2 * m + 2 ≤ n := by simp only [m, michelParam]; omega
  obtain ⟨x, y, hpxy, hqyx⟩ := exists_inverted_pair hne
  set px := (π.symm x).val
  set py := (π.symm y).val
  set qy := (σ.symm y).val
  set qx := (σ.symm x).val
  have hpx_lt : px < m := (π.symm x).isLt
  have hpy_lt : py < m := (π.symm y).isLt
  have hqy_lt : qy < m := (σ.symm y).isLt
  have hqx_lt : qx < m := (σ.symm x).isLt
  set D := dπ + dσ
  have hD_pos : 0 < D := by omega
  -- State at time `t`, decomposed into block `b = t / (m + 1)` and offset `j = t % (m + 1)`
  let stVal : ℕ → ℕ := fun t =>
    let b := t / (m + 1)
    let j := t % (m + 1)
    if b < a + D then 0
    else
      let r := (b - a) % D
      if r = 0 then
        if j ≤ px then 1 + x.val
        else if j ≤ py then m + 1
        else m + 2 + y.val
      else if r < dπ then m + 2 + y.val
      else if r = dπ then
        if j ≤ qy then 1 + y.val
        else if j ≤ qx then m + 1
        else m + 2 + x.val
      else m + 2 + x.val
  have hst_lt : ∀ t, stVal t < n := by
    intro t
    simp only [stVal]
    split_ifs <;> omega
  let run : ωSequence (Fin n) := ⟨fun t => ⟨stVal t, hst_lt t⟩⟩
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · -- Start state at `t = 0`
    change stVal 0 = 0
    simp only [stVal, Nat.zero_div, show 0 < a + D by omega, ↓reduceIte]
  · -- Every transition is valid
    intro t
    set b := t / (m + 1)
    set j := t % (m + 1)
    have hj_lt : j < m + 1 := Nat.mod_lt t (Nat.succ_pos m)
    have ht_eq : t = b * (m + 1) + j := by
      have := Nat.div_add_mod t (m + 1); dsimp only [b, j]; linarith
    have hw_eq := mixedWord_apply π σ a dπ dσ hdπ b j (by omega)
    rw [← ht_eq] at hw_eq
    change michelTr n ⟨stVal t, hst_lt t⟩ (mixedWord π σ a dπ dσ hdπ t)
      ⟨stVal (t + 1), hst_lt (t + 1)⟩
    refine ⟨h2m, ?_⟩
    by_cases hjm : j < m
    · -- Within the same block: `(t + 1) / (m + 1) = b` and `(t + 1) % (m + 1) = j + 1`
      have hdiv1 : (t + 1) / (m + 1) = b := by
        have : t + 1 = (m + 1) * b + (j + 1) := by linarith
        rw [this, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod1 : (t + 1) % (m + 1) = j + 1 := by
        have : t + 1 = (m + 1) * b + (j + 1) := by linarith
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hba : b < a + D
      · left
        refine ⟨?_, Or.inl ?_⟩
        · simp only [stVal, b, hba, ↓reduceIte]
        · simp only [stVal, hdiv1, hba, ↓reduceIte]
      · have hnotba : ¬(b < a) := by omega
        set r := (b - a) % D
        by_cases hr0 : r = 0
        · have hword : mixedWord π σ a dπ dσ hdπ t = (π ⟨j, hjm⟩).castSucc := by
            rw [hw_eq]
            simp only [hnotba, false_or, show r < dπ by omega, ↓reduceIte]
            exact permWord_getElem_lt π hjm
          have hne_last : mixedWord π σ a dπ dσ hdπ t ≠ Fin.last m := by
            rw [hword]; exact Fin.castSucc_ne_last _
          by_cases hj1 : j < px
          · right; left
            have hst0 : stVal t = 1 + x.val := by
              simp only [stVal, b, j, hba, ↓reduceIte, r, hr0, show j ≤ px by omega]
            have hst1 : stVal (t + 1) = 1 + x.val := by
              simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hr0, show j + 1 ≤ px by omega]
            refine ⟨by dsimp only; omega, by dsimp only; omega,
              Or.inl ⟨hne_last, Fin.ext (by simp [hst0, hst1])⟩⟩
          · by_cases hj2 : j = px
            · right; left
              have hst0 : stVal t = 1 + x.val := by
                simp only [stVal, b, j, hba, ↓reduceIte, r, hr0, show j ≤ px by omega]
              have hst1 : stVal (t + 1) = m + 1 := by
                simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hr0,
                  show ¬(j + 1 ≤ px) by omega, show j + 1 ≤ py by omega]
              have hx_eq : (mixedWord π σ a dπ dσ hdπ t).val = x.val := by
                rw [hword, Fin.val_castSucc]
                have : (⟨j, hjm⟩ : Fin m) = π.symm x := Fin.ext hj2
                rw [this, Equiv.apply_symm_apply]
              refine ⟨by dsimp only; omega, by dsimp only; omega,
                Or.inr ⟨by dsimp only; omega, hst1⟩⟩
            · by_cases hj3 : j < py
              · right; right; left
                have hst0 : stVal t = m + 1 := by
                  simp only [stVal, b, j, hba, ↓reduceIte, r, hr0,
                    show ¬(j ≤ px) by omega, show j ≤ py by omega]
                have hst1 : stVal (t + 1) = m + 1 := by
                  simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hr0,
                    show ¬(j + 1 ≤ px) by omega, show j + 1 ≤ py by omega]
                refine ⟨hst0, Or.inl ⟨hne_last, Fin.ext (by simp [hst0, hst1])⟩⟩
              · by_cases hj4 : j = py
                · right; right; left
                  have hst0 : stVal t = m + 1 := by
                    simp only [stVal, b, j, hba, ↓reduceIte, r, hr0,
                      show ¬(j ≤ px) by omega, show j ≤ py by omega]
                  have hst1 : stVal (t + 1) = m + 2 + y.val := by
                    simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hr0,
                      show ¬(j + 1 ≤ px) by omega, show ¬(j + 1 ≤ py) by omega]
                  have hy_eq : (mixedWord π σ a dπ dσ hdπ t).val = y.val := by
                    rw [hword, Fin.val_castSucc]
                    have : (⟨j, hjm⟩ : Fin m) = π.symm y := Fin.ext hj4
                    rw [this, Equiv.apply_symm_apply]
                  refine ⟨hst0, Or.inr ⟨hne_last, by dsimp only; omega⟩⟩
                · right; right; right
                  have hst0 : stVal t = m + 2 + y.val := by
                    simp only [stVal, b, j, hba, ↓reduceIte, r, hr0,
                      show ¬(j ≤ px) by omega, show ¬(j ≤ py) by omega]
                  have hst1 : stVal (t + 1) = m + 2 + y.val := by
                    simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hr0,
                      show ¬(j + 1 ≤ px) by omega, show ¬(j + 1 ≤ py) by omega]
                  refine ⟨by dsimp only; omega, by dsimp only; omega,
                    Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
        · by_cases hrdπ : r < dπ
          · right; right; right
            have hst0 : stVal t = m + 2 + y.val := by
              simp only [stVal, b, hba, ↓reduceIte, r, hr0, hrdπ]
            have hst1 : stVal (t + 1) = m + 2 + y.val := by
              simp only [stVal, hdiv1, hba, ↓reduceIte, r, hr0, hrdπ]
            refine ⟨by dsimp only; omega, by dsimp only; omega,
              Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
          · by_cases hreq : r = dπ
            · have hword : mixedWord π σ a dπ dσ hdπ t = (σ ⟨j, hjm⟩).castSucc := by
                rw [hw_eq]
                simp only [hnotba, false_or, show ¬(r < dπ) by omega, ↓reduceIte]
                exact permWord_getElem_lt σ hjm
              have hne_last : mixedWord π σ a dπ dσ hdπ t ≠ Fin.last m := by
                rw [hword]; exact Fin.castSucc_ne_last _
              by_cases hj1 : j < qy
              · right; left
                have hst0 : stVal t = 1 + y.val := by
                  simp only [stVal, b, j, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                    Nat.lt_irrefl dπ, show j ≤ qy by omega]
                have hst1 : stVal (t + 1) = 1 + y.val := by
                  simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                    Nat.lt_irrefl dπ, show j + 1 ≤ qy by omega]
                refine ⟨by dsimp only; omega, by dsimp only; omega,
                  Or.inl ⟨hne_last, Fin.ext (by simp [hst0, hst1])⟩⟩
              · by_cases hj2 : j = qy
                · right; left
                  have hst0 : stVal t = 1 + y.val := by
                    simp only [stVal, b, j, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                      Nat.lt_irrefl dπ, show j ≤ qy by omega]
                  have hst1 : stVal (t + 1) = m + 1 := by
                    simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                      Nat.lt_irrefl dπ, show ¬(j + 1 ≤ qy) by omega, show j + 1 ≤ qx by omega]
                  have hy_eq : (mixedWord π σ a dπ dσ hdπ t).val = y.val := by
                    rw [hword, Fin.val_castSucc]
                    have : (⟨j, hjm⟩ : Fin m) = σ.symm y := Fin.ext hj2
                    rw [this, Equiv.apply_symm_apply]
                  refine ⟨by dsimp only; omega, by dsimp only; omega,
                    Or.inr ⟨by dsimp only; omega, hst1⟩⟩
                · by_cases hj3 : j < qx
                  · right; right; left
                    have hst0 : stVal t = m + 1 := by
                      simp only [stVal, b, j, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                        Nat.lt_irrefl dπ, show ¬(j ≤ qy) by omega, show j ≤ qx by omega]
                    have hst1 : stVal (t + 1) = m + 1 := by
                      simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hreq,
                        show dπ ≠ 0 by omega, Nat.lt_irrefl dπ,
                        show ¬(j + 1 ≤ qy) by omega, show j + 1 ≤ qx by omega]
                    refine ⟨hst0, Or.inl ⟨hne_last, Fin.ext (by simp [hst0, hst1])⟩⟩
                  · by_cases hj4 : j = qx
                    · right; right; left
                      have hst0 : stVal t = m + 1 := by
                        simp only [stVal, b, j, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                          Nat.lt_irrefl dπ, show ¬(j ≤ qy) by omega, show j ≤ qx by omega]
                      have hst1 : stVal (t + 1) = m + 2 + x.val := by
                        simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hreq,
                          show dπ ≠ 0 by omega, Nat.lt_irrefl dπ,
                          show ¬(j + 1 ≤ qy) by omega, show ¬(j + 1 ≤ qx) by omega]
                      have hx_eq : (mixedWord π σ a dπ dσ hdπ t).val = x.val := by
                        rw [hword, Fin.val_castSucc]
                        have : (⟨j, hjm⟩ : Fin m) = σ.symm x := Fin.ext hj4
                        rw [this, Equiv.apply_symm_apply]
                      refine ⟨hst0, Or.inr ⟨hne_last, by dsimp only; omega⟩⟩
                    · right; right; right
                      have hst0 : stVal t = m + 2 + x.val := by
                        simp only [stVal, b, j, hba, ↓reduceIte, r, hreq, show dπ ≠ 0 by omega,
                          Nat.lt_irrefl dπ, show ¬(j ≤ qy) by omega, show ¬(j ≤ qx) by omega]
                      have hst1 : stVal (t + 1) = m + 2 + x.val := by
                        simp only [stVal, hdiv1, hmod1, hba, ↓reduceIte, r, hreq,
                          show dπ ≠ 0 by omega, Nat.lt_irrefl dπ,
                          show ¬(j + 1 ≤ qy) by omega, show ¬(j + 1 ≤ qx) by omega]
                      refine ⟨by dsimp only; omega, by dsimp only; omega,
                        Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
            · right; right; right
              have hst0 : stVal t = m + 2 + x.val := by
                simp only [stVal, b, hba, ↓reduceIte, r, hr0, hrdπ, hreq]
              have hst1 : stVal (t + 1) = m + 2 + x.val := by
                simp only [stVal, hdiv1, hba, ↓reduceIte, r, hr0, hrdπ, hreq]
              refine ⟨by dsimp only; omega, by dsimp only; omega,
                Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
    · -- End of block (`j = m`): `w t = Fin.last m`, next time is `(b + 1, 0)`
      have hjeq : j = m := by omega
      have hword : mixedWord π σ a dπ dσ hdπ t = Fin.last m := by
        rw [hw_eq]
        split_ifs
        · simpa [hjeq] using permWord_getElem_last π
        · simpa [hjeq] using permWord_getElem_last σ
      have hdiv1 : (t + 1) / (m + 1) = b + 1 := by
        have : t + 1 = (b + 1) * (m + 1) := by linarith
        rw [this, Nat.mul_div_cancel _ (by omega : 0 < m + 1)]
      have hmod1 : (t + 1) % (m + 1) = 0 := by
        have : t + 1 = (b + 1) * (m + 1) := by linarith
        rw [this, Nat.mul_mod_left]
      by_cases hb1 : b + 1 < a + D
      · left
        have hba : b < a + D := by omega
        refine ⟨by simp only [stVal, b, hba, ↓reduceIte], Or.inl ?_⟩
        simp only [stVal, hdiv1, hb1, ↓reduceIte]
      · by_cases hb2 : b + 1 = a + D
        · left
          have hba : b < a + D := by omega
          have hst0 : stVal t = 0 := by simp only [stVal, b, hba, ↓reduceIte]
          have hst1 : stVal (t + 1) = 1 + x.val := by
            have hrem0 : (b + 1 - a) % D = 0 := by
              rw [show b + 1 - a = D by omega, Nat.mod_self]
            simp only [stVal, hdiv1, hmod1, show ¬(b + 1 < a + D) by omega, ↓reduceIte,
              hrem0, Nat.zero_le]
          refine ⟨hst0, Or.inr ⟨hword, by dsimp only; omega, by dsimp only; omega⟩⟩
        · have hba : ¬(b < a + D) := by omega
          have hba1 : ¬(b + 1 < a + D) := by omega
          set r := (b - a) % D
          have hr_lt : r < D := Nat.mod_lt _ hD_pos
          have hr1 : (b + 1 - a) % D = (r + 1) % D := by
            rw [show b + 1 - a = (b - a) + 1 by omega]
            dsimp only [r]
            rw [Nat.add_mod (b - a) 1, Nat.add_mod ((b - a) % D) 1, Nat.mod_mod]
          have hjm_eq : t % (m + 1) = m := hjeq
          have hst_m : ∀ (c : ℕ), (if r < dπ then m + 2 + y.val else m + 2 + x.val) = c →
              stVal t = c := by
            intro c hc
            rw [← hc]
            simp only [stVal, show t / (m + 1) = b from rfl, hjm_eq, hba,
              show (b - a) % D = r from rfl, ↓reduceIte]
            split_ifs <;> omega
          right; right; right
          by_cases hrdπ : r + 1 < dπ
          · have hst0 : stVal t = m + 2 + y.val :=
              hst_m _ (by simp [show r < dπ by omega])
            have hst1 : stVal (t + 1) = m + 2 + y.val := by
              have hrem1 : (b + 1 - a) % D = r + 1 := by
                rw [hr1, Nat.mod_eq_of_lt (by omega)]
              simp only [stVal, hdiv1, hba1, ↓reduceIte, hrem1,
                show r + 1 ≠ 0 by omega, hrdπ]
            refine ⟨by dsimp only; omega, by dsimp only; omega,
              Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
          · by_cases hreq : r + 1 = dπ
            · have hst0 : stVal t = m + 2 + y.val :=
                hst_m _ (by simp [show r < dπ by omega])
              have hst1 : stVal (t + 1) = 1 + y.val := by
                have hrem1 : (b + 1 - a) % D = dπ := by
                  rw [hr1, hreq, Nat.mod_eq_of_lt (by omega)]
                simp only [stVal, hdiv1, hmod1, hba1, ↓reduceIte, hrem1,
                  show dπ ≠ 0 by omega, show ¬(dπ < dπ) by omega, Nat.zero_le]
              refine ⟨by dsimp only; omega, by dsimp only; omega,
                Or.inr ⟨hword, by dsimp only; omega⟩⟩
            · by_cases hrD : r + 1 < D
              · have hst0 : stVal t = m + 2 + x.val :=
                  hst_m _ (by simp [show ¬(r < dπ) by omega])
                have hst1 : stVal (t + 1) = m + 2 + x.val := by
                  have hrem1 : (b + 1 - a) % D = r + 1 := by
                    rw [hr1, Nat.mod_eq_of_lt hrD]
                  simp only [stVal, hdiv1, hba1, ↓reduceIte, hrem1,
                    show r + 1 ≠ 0 by omega, show ¬(r + 1 < dπ) by omega,
                    show r + 1 ≠ dπ by omega]
                refine ⟨by dsimp only; omega, by dsimp only; omega,
                  Or.inl (Fin.ext (by simp [hst0, hst1]))⟩
              · have hr_last : r + 1 = D := by omega
                have hst0 : stVal t = m + 2 + x.val :=
                  hst_m _ (by simp [show ¬(r < dπ) by omega])
                have hst1 : stVal (t + 1) = 1 + x.val := by
                  have hrem1 : (b + 1 - a) % D = 0 := by
                    rw [hr1, hr_last, Nat.mod_self]
                  simp only [stVal, hdiv1, hmod1, hba1, ↓reduceIte, hrem1, Nat.zero_le]
                refine ⟨by dsimp only; omega, by dsimp only; omega,
                  Or.inr ⟨hword, by dsimp only; omega⟩⟩
  · -- Infinitely often in `accept` (`val = m + 1`): at `b = a + (N + 1) * D`, offset `px + 1`
    rw [Filter.frequently_atTop]
    intro N
    set b := a + (N + 1) * D
    refine ⟨b * (m + 1) + (px + 1), ?_, ?_⟩
    · have : N + 1 ≤ b := by dsimp only [b]; nlinarith
      nlinarith
    · change stVal (b * (m + 1) + (px + 1)) = m + 1
      have hdiv : (b * (m + 1) + (px + 1)) / (m + 1) = b := by
        rw [Nat.mul_comm b (m + 1), Nat.mul_add_div (by omega : 0 < m + 1),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (b * (m + 1) + (px + 1)) % (m + 1) = px + 1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hrem : (b - a) % D = 0 := by
        rw [show b - a = (N + 1) * D by omega, Nat.mul_mod_left]
      have hge_b : ¬(b < a + D) := by
        dsimp only [b]
        have : D ≤ (N + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos N)
        omega
      simp only [stVal, hdiv, hmod, hge_b, ↓reduceIte,
        hrem, show ¬(px + 1 ≤ px) by omega, show px + 1 ≤ py by omega]

/-- Michel's complementation lower bound: any finite NBA agreeing with the complement of
`michelNBA n` on all ultimately periodic words has at least `(michelParam n)!` states. -/
public theorem card_nba_compl_michel_ge {S : Type*} [Fintype S] (n : ℕ) (hn : 2 ≤ n)
    (B' : NA.Buchi S (Fin (michelParam n + 1)))
    (heq : ∀ p : UpPair (Fin (michelParam n + 1)),
      ωAcceptor.Accepts B' p.toOmegaSequence ↔
        ¬ ωAcceptor.Accepts (michelNBA n) p.toOmegaSequence) :
    (michelParam n).factorial ≤ Fintype.card S := by
  classical
  let m := michelParam n
  have hex : ∀ π : Equiv.Perm (Fin m),
      ∃ r : ωSequence S, ∃ k₁ k₂ j : ℕ,
        B'.Run (permOmega π) r ∧ k₁ < k₂ ∧
        r (k₁ * (m + 1)) = r (k₂ * (m + 1)) ∧
        k₁ * (m + 1) ≤ j ∧ j < k₂ * (m + 1) ∧ r j ∈ B'.accept := by
    intro π
    have hacc : ωAcceptor.Accepts B' (permOmega π) :=
      (heq (permUpPair π)).mpr (not_accepts_permOmega n π)
    obtain ⟨r, hrun, hfreq⟩ := hacc
    let f : ωSequence S := ⟨fun k => r (k * (m + 1))⟩
    obtain ⟨s, -, hs_inf⟩ :=
      (ωSequence.frequently_in_finite_type (s := Set.univ) (xs := f)).mp
        (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => Set.mem_univ _))
    rw [Filter.frequently_atTop] at hs_inf hfreq
    obtain ⟨k₁, _, hk₁⟩ := hs_inf 0
    obtain ⟨j, hj_ge, hj_acc⟩ := hfreq (k₁ * (m + 1))
    obtain ⟨k₂, hk₂_ge, hk₂⟩ := hs_inf (j + 1)
    have hk₂_gt : j < k₂ * (m + 1) := by
      have : k₂ ≤ k₂ * (m + 1) := Nat.le_mul_of_pos_right k₂ (by omega)
      omega
    have hk₁₂ : k₁ < k₂ := by
      have : k₁ * (m + 1) < k₂ * (m + 1) := lt_of_le_of_lt hj_ge hk₂_gt
      exact Nat.lt_of_mul_lt_mul_right this
    exact ⟨r, k₁, k₂, j, hrun, hk₁₂, hk₁.trans hk₂.symm, hj_ge, hk₂_gt, hj_acc⟩
  choose r k₁ k₂ ja hrun hk_lt hloop hja_ge hja_lt hja_acc using hex
  let st : Equiv.Perm (Fin m) → S := fun π => r π (k₁ π * (m + 1))
  have hinj : Function.Injective st := by
    intro π σ hst_eq
    by_contra hne
    set dπ := k₂ π - k₁ π
    set dσ := k₂ σ - k₁ σ
    have hdπ : 0 < dπ := Nat.sub_pos_of_lt (hk_lt π)
    have hdσ : 0 < dσ := Nat.sub_pos_of_lt (hk_lt σ)
    set D := dπ + dσ
    set w := mixedWord π σ (k₁ π) dπ dσ hdπ
    set pLen := k₁ π * (m + 1)
    set perLen := D * (m + 1)
    set πLen := dπ * (m + 1)
    have hπ_pos : 0 < πLen := Nat.mul_pos hdπ (by omega)
    have hπ_lt_per : πLen < perLen := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hper_pos : 0 < perLen := lt_trans hπ_pos hπ_lt_per
    let rho : ωSequence S := ⟨fun t =>
      if t < pLen then r π t
      else
        let off := (t - pLen) % perLen
        if off < πLen then r π (pLen + off)
        else r σ (k₁ σ * (m + 1) + (off - πLen))⟩
    have hrho_run : B'.Run w rho := by
      refine ⟨?_, ?_⟩
      · by_cases hp0 : 0 < pLen
        · change (if 0 < pLen then _ else _) ∈ B'.start
          simp only [hp0, ↓reduceIte]
          exact (hrun π).start
        · have hp_zero : pLen = 0 := by omega
          change (if 0 < pLen then _ else _) ∈ B'.start
          simp only [hp_zero, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, Nat.zero_mod, hπ_pos,
            Nat.zero_add]
          exact (hrun π).start
      · intro t
        set b := t / (m + 1)
        set j := t % (m + 1)
        have hj_lt : j < m + 1 := Nat.mod_lt t (by omega : 0 < m + 1)
        have ht_eq : t = b * (m + 1) + j := by
          have := Nat.div_add_mod t (m + 1); dsimp only [b, j]; linarith
        have hw_t : w t = if b < k₁ π ∨ (b - k₁ π) % D < dπ then
            (permWord π)[j]'(by rw [permWord_length]; omega)
            else (permWord σ)[j]'(by rw [permWord_length]; omega) := by
          conv_lhs => rw [ht_eq]
          exact mixedWord_apply π σ (k₁ π) dπ dσ hdπ b j (by omega)
        have hperm_eq : ∀ (τ : Equiv.Perm (Fin m)) (b' : ℕ),
            permOmega τ (b' * (m + 1) + j) =
              (permWord τ)[j]'(by rw [permWord_length]; omega) := by
          intro τ b'
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | hjeq
          · rw [permOmega_apply_lt τ b' j hlt, permWord_getElem_lt τ hlt]
          · simp only [hjeq, permOmega_apply_last τ b', permWord_getElem_last τ]
        have hba_iff : b < k₁ π ↔ t < pLen := by
          constructor
          · intro hlt
            have : (b + 1) * (m + 1) ≤ k₁ π * (m + 1) := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          · intro hlt
            by_contra hge
            have : k₁ π * (m + 1) ≤ b * (m + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
            omega
        by_cases ht1 : t + 1 < pLen
        · have ht0 : t < pLen := by omega
          have hba : b < k₁ π := hba_iff.mpr ht0
          have hw' : w t = permOmega π t := by
            rw [hw_t]; simp only [hba, true_or, ↓reduceIte]; rw [ht_eq, hperm_eq π b]
          have hr0 : rho t = r π t := by
            change (if t < pLen then _ else _) = _; simp only [ht0, ↓reduceIte]
          have hr1 : rho (t + 1) = r π (t + 1) := by
            change (if t + 1 < pLen then _ else _) = _; simp only [ht1, ↓reduceIte]
          rw [hr0, hr1, hw']
          exact (hrun π).trans t
        · by_cases ht0 : t < pLen
          · have hteq : t + 1 = pLen := by omega
            have hba : b < k₁ π := hba_iff.mpr ht0
            have hw' : w t = permOmega π t := by
              rw [hw_t]; simp only [hba, true_or, ↓reduceIte]; rw [ht_eq, hperm_eq π b]
            have hr0 : rho t = r π t := by
              change (if t < pLen then _ else _) = _; simp only [ht0, ↓reduceIte]
            have hr1 : rho (t + 1) = r π (t + 1) := by
              change (if t + 1 < pLen then _ else _) = _
              simp only [hteq, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mod, hπ_pos,
                Nat.add_zero]
            rw [hr0, hr1, hw']
            exact (hrun π).trans t
          · have hge : pLen ≤ t := Nat.le_of_not_lt ht0
            have hge1 : ¬(t + 1 < pLen) := by omega
            set off := (t - pLen) % perLen
            have hoff_lt : off < perLen := Nat.mod_lt _ hper_pos
            have hba : ¬(b < k₁ π) := fun h => ht0 (hba_iff.mp h)
            have hkb : k₁ π ≤ b := Nat.le_of_not_lt hba
            have hsub_t : t - pLen = (b - k₁ π) * (m + 1) + j := by
              have h1 : k₁ π * (m + 1) + (b - k₁ π) * (m + 1) = b * (m + 1) := by
                rw [← Nat.add_mul, Nat.add_sub_of_le hkb]
              omega
            have hoff_eq : off = ((b - k₁ π) % D) * (m + 1) + j := by
              have hlt_r := Nat.mod_lt (b - k₁ π) (by omega : 0 < D)
              have hbound : ((b - k₁ π) % D) * (m + 1) + j < D * (m + 1) := by
                have : ((b - k₁ π) % D + 1) * (m + 1) ≤ D * (m + 1) :=
                  Nat.mul_le_mul_right _ hlt_r
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
              have hrew : (b - k₁ π) * (m + 1) + j =
                  ((b - k₁ π) / D) * (D * (m + 1)) + (((b - k₁ π) % D) * (m + 1) + j) := by
                have h1 : b - k₁ π = D * ((b - k₁ π) / D) + (b - k₁ π) % D :=
                  (Nat.div_add_mod (b - k₁ π) D).symm
                calc (b - k₁ π) * (m + 1) + j
                    = (D * ((b - k₁ π) / D) + (b - k₁ π) % D) * (m + 1) + j := by rw [← h1]
                  _ = ((b - k₁ π) / D) * (D * (m + 1)) + (((b - k₁ π) % D) * (m + 1) + j) := by
                    ring
              change (t - pLen) % (D * (m + 1)) = _
              rw [hsub_t, hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbound]
            have hrem_iff : (b - k₁ π) % D < dπ ↔ off < πLen := by
              rw [hoff_eq]
              constructor
              · intro hlt
                have : ((b - k₁ π) % D + 1) * (m + 1) ≤ dπ * (m + 1) :=
                  Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
              · intro hlt
                by_contra hge'
                have : dπ * (m + 1) ≤ ((b - k₁ π) % D) * (m + 1) :=
                  Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge')
                omega
            have hoff1 : (t + 1 - pLen) % perLen = (off + 1) % perLen := by
              rw [show t + 1 - pLen = (t - pLen) + 1 by omega]
              dsimp only [off]
              rw [Nat.add_mod (t - pLen) 1, Nat.add_mod ((t - pLen) % perLen) 1, Nat.mod_mod]
            by_cases h1 : off + 1 < πLen
            · have hoff_π : off < πLen := by omega
              have hrem_lt : (b - k₁ π) % D < dπ := hrem_iff.mpr hoff_π
              have hw' : w t = permOmega π (pLen + off) := by
                rw [hw_t]; simp only [hrem_lt, or_true, ↓reduceIte]
                have heq' : pLen + off = (k₁ π + (b - k₁ π) % D) * (m + 1) + j := by
                  rw [hoff_eq]; dsimp only [pLen]; ring
                rw [heq', hperm_eq π]
              have hr0 : rho t = r π (pLen + off) := by
                change (if t < pLen then _ else _) = _
                simp only [ht0, ↓reduceIte, show (t - pLen) % perLen = off from rfl, hoff_π]
              have hr1 : rho (t + 1) = r π (pLen + off + 1) := by
                have hmod' : (t + 1 - pLen) % perLen = off + 1 := by
                  rw [hoff1, Nat.mod_eq_of_lt (lt_trans h1 hπ_lt_per)]
                change (if t + 1 < pLen then _ else _) = _
                simp only [hge1, ↓reduceIte, hmod', h1, Nat.add_assoc]
              rw [hr0, hr1, hw']
              exact (hrun π).trans (pLen + off)
            · by_cases h2 : off + 1 = πLen
              · have hoff_π : off < πLen := by omega
                have hrem_lt : (b - k₁ π) % D < dπ := hrem_iff.mpr hoff_π
                have hw' : w t = permOmega π (pLen + off) := by
                  rw [hw_t]; simp only [hrem_lt, or_true, ↓reduceIte]
                  have heq' : pLen + off = (k₁ π + (b - k₁ π) % D) * (m + 1) + j := by
                    rw [hoff_eq]; dsimp only [pLen]; ring
                  rw [heq', hperm_eq π]
                have hr0 : rho t = r π (pLen + off) := by
                  change (if t < pLen then _ else _) = _
                  simp only [ht0, ↓reduceIte, show (t - pLen) % perLen = off from rfl, hoff_π]
                have hr1 : rho (t + 1) = r π (pLen + off + 1) := by
                  have hmod' : (t + 1 - pLen) % perLen = πLen := by
                    rw [hoff1, h2, Nat.mod_eq_of_lt hπ_lt_per]
                  change (if t + 1 < pLen then _ else _) = _
                  simp only [hge1, ↓reduceIte, hmod', Nat.lt_irrefl, Nat.sub_self, Nat.add_zero]
                  have heq2 : pLen + off + 1 = k₂ π * (m + 1) := by
                    have hsum : pLen + πLen = k₂ π * (m + 1) := by
                      dsimp only [pLen, πLen]
                      rw [← Nat.add_mul, show k₁ π + dπ = k₂ π by omega]
                    omega
                  rw [heq2, ← hloop π]
                  exact hst_eq.symm
                rw [hr0, hr1, hw']
                exact (hrun π).trans (pLen + off)
              · have hnot_π : ¬(off < πLen) := by omega
                have hrem_ge : ¬((b - k₁ π) % D < dπ) := fun h => hnot_π (hrem_iff.mp h)
                have hw' : w t = permOmega σ (k₁ σ * (m + 1) + (off - πLen)) := by
                  rw [hw_t]; simp only [hba, hrem_ge, or_self, ↓reduceIte]
                  have hdge : dπ ≤ (b - k₁ π) % D := Nat.le_of_not_lt hrem_ge
                  have hsub_off : off - πLen = ((b - k₁ π) % D - dπ) * (m + 1) + j := by
                    have h1 : dπ * (m + 1) + ((b - k₁ π) % D - dπ) * (m + 1) =
                        ((b - k₁ π) % D) * (m + 1) := by
                      rw [← Nat.add_mul, Nat.add_sub_of_le hdge]
                    omega
                  have heq' : k₁ σ * (m + 1) + (off - πLen) =
                      (k₁ σ + ((b - k₁ π) % D - dπ)) * (m + 1) + j := by
                    rw [hsub_off]; ring
                  rw [heq', hperm_eq σ]
                have hr0 : rho t = r σ (k₁ σ * (m + 1) + (off - πLen)) := by
                  change (if t < pLen then _ else _) = _
                  simp only [ht0, ↓reduceIte, show (t - pLen) % perLen = off from rfl, hnot_π]
                by_cases h3 : off + 1 < perLen
                · have hr1 : rho (t + 1) = r σ (k₁ σ * (m + 1) + (off - πLen) + 1) := by
                    have hmod' : (t + 1 - pLen) % perLen = off + 1 := by
                      rw [hoff1, Nat.mod_eq_of_lt h3]
                    have hnot' : ¬(off + 1 < πLen) := by omega
                    change (if t + 1 < pLen then _ else _) = _
                    simp only [hge1, ↓reduceIte, hmod', hnot']
                    congr 1; omega
                  rw [hr0, hr1, hw']
                  exact (hrun σ).trans (k₁ σ * (m + 1) + (off - πLen))
                · have h3eq : off + 1 = perLen := by omega
                  have hr1 : rho (t + 1) = r σ (k₁ σ * (m + 1) + (off - πLen) + 1) := by
                    have hmod' : (t + 1 - pLen) % perLen = 0 := by
                      rw [hoff1, h3eq, Nat.mod_self]
                    change (if t + 1 < pLen then _ else _) = _
                    simp only [hge1, ↓reduceIte, hmod', hπ_pos, Nat.add_zero]
                    have heq2 : k₁ σ * (m + 1) + (off - πLen) + 1 = k₂ σ * (m + 1) := by
                      have hdiff : perLen - πLen = dσ * (m + 1) := by
                        have hsum : πLen + dσ * (m + 1) = perLen := by
                          dsimp only [πLen, perLen, D]; ring
                        omega
                      have hsum2 : k₁ σ * (m + 1) + dσ * (m + 1) = k₂ σ * (m + 1) := by
                        rw [← Nat.add_mul, show k₁ σ + dσ = k₂ σ by omega]
                      omega
                    rw [heq2, ← hloop σ]
                    exact hst_eq
                  rw [hr0, hr1, hw']
                  exact (hrun σ).trans (k₁ σ * (m + 1) + (off - πLen))
    have hrho_acc : ωAcceptor.Accepts B' w := by
      refine ⟨rho, hrho_run, ?_⟩
      rw [Filter.frequently_atTop]
      intro N
      set off_a := ja π - pLen
      have hoff_a_lt : off_a < πLen := by
        have h1 := hja_ge π; have h2 := hja_lt π
        have h3 : k₂ π * (m + 1) = pLen + πLen := by
          dsimp only [pLen, πLen]
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt (hk_lt π))]
        omega
      refine ⟨pLen + N * perLen + off_a, ?_, ?_⟩
      · have : N ≤ N * perLen := Nat.le_mul_of_pos_right N hper_pos
        omega
      · have hge' : ¬(pLen + N * perLen + off_a < pLen) := by omega
        have hmod' : (pLen + N * perLen + off_a - pLen) % perLen = off_a := by
          rw [show pLen + N * perLen + off_a - pLen = N * perLen + off_a by omega,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_trans hoff_a_lt hπ_lt_per)]
        change (if pLen + N * perLen + off_a < pLen then _ else _) ∈ B'.accept
        simp only [hge', ↓reduceIte, hmod', hoff_a_lt]
        rw [show pLen + off_a = ja π by have := hja_ge π; omega]
        exact hja_acc π
    have hnot : ¬ ωAcceptor.Accepts (michelNBA n) w :=
      (heq (mixedUpPair π σ (k₁ π) dπ dσ hdπ)).mp hrho_acc
    exact hnot (accepts_mixedWord hn hne (k₁ π) dπ dσ hdπ hdσ)
  calc m.factorial = (Fintype.card (Fin m)).factorial := by simp
    _ = Fintype.card (Equiv.Perm (Fin m)) := (Fintype.card_perm).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective st hinj

/-- **Theorem 8 (exact factorial form, `main.tex:575-577`)**: For every `n ≥ 2`, any saturated
FDFA characterizing `ωAcceptor.language (michelNBA n)` has size `(m, k)` satisfying
`((n - 2) / 2)! ≤ 3 * (max m k) ^ 5`. -/
public theorem fdfa_michel_factorial_lower_bound {Q : Type*} {P : Q → Type*}
    [Fintype Q] [∀ q, Fintype (P q)] (n : ℕ) (hn : 2 ≤ n)
    (F : FDFA Q P (Fin (michelParam n + 1)))
    (hsat : F.IsSaturated)
    (hchar : Characterizes F.language (ωAcceptor.language (michelNBA n))) :
    (michelParam n).factorial ≤ 3 * (max F.size.1 F.size.2) ^ 5 := by
  classical
  have hsat_c : F.compl.IsSaturated := (F.isSaturated_compl_iff).mpr hsat
  let B' := fdfaToNBA F.compl
  have hchar_c := characterizes_fdfaToNBA F.compl hsat_c
  have heq : ∀ p : UpPair (Fin (michelParam n + 1)),
      ωAcceptor.Accepts B' p.toOmegaSequence ↔
        ¬ ωAcceptor.Accepts (michelNBA n) p.toOmegaSequence := by
    intro p
    have h1 : p.toOmegaSequence ∈ ωAcceptor.language B' ↔ p ∈ F.compl.language :=
      ((characterizes_iff F.compl.language (ωAcceptor.language B')).mp hchar_c p).symm
    have h2 : p ∈ F.compl.language ↔ ¬(p ∈ F.language) := by
      rw [F.language_compl]
      rfl
    have h3 : p ∈ F.language ↔ p.toOmegaSequence ∈ ωAcceptor.language (michelNBA n) :=
      (characterizes_iff F.language (ωAcceptor.language (michelNBA n))).mp hchar p
    exact h1.trans (h2.trans h3.not)
  have hge := card_nba_compl_michel_ge n hn B' heq
  have hsz1 : 1 ≤ F.size.1 := by
    rw [FDFA.size_fst]
    exact Fintype.card_pos_iff.mpr ⟨F.leading.start⟩
  have hsz2 : 1 ≤ F.size.2 := by
    rw [FDFA.size_snd]
    exact le_trans (Fintype.card_pos_iff.mpr ⟨(F.progress F.leading.start).start⟩)
      (Finset.le_sup (f := fun q => Fintype.card (P q)) (Finset.mem_univ F.leading.start))
  have hle := card_fdfaToNBA_le_three_mul F.compl (by rw [F.size_compl]; exact hsz1)
    (by rw [F.size_compl]; exact hsz2)
  rw [F.size_compl] at hle
  set M := max F.size.1 F.size.2
  have h1 : F.size.1 ≤ M := le_max_left _ _
  have h2 : F.size.2 ≤ M := le_max_right _ _
  have hpow : 3 * F.size.1 ^ 2 * F.size.2 ^ 3 ≤ 3 * M ^ 5 := by
    have ha : F.size.1 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
    have hb : F.size.2 ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left h2 3
    calc 3 * F.size.1 ^ 2 * F.size.2 ^ 3
        ≤ 3 * M ^ 2 * M ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hb
      _ = 3 * M ^ 5 := by ring
  exact hge.trans (hle.trans hpow)

/-- Elementary factorial lower bound: `(m / 2) ^ (m / 2) ≤ m!`. -/
private theorem half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m.factorial := by
  have hprod : (Finset.Icc 1 m).prod (fun i => i) = m.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.mul_comm]
  rw [← hprod]
  have hsub : Finset.Icc (m / 2 + 1) m ⊆ Finset.Icc 1 m := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  have hle1 : (Finset.Icc (m / 2 + 1) m).prod (fun i => i) ≤
      (Finset.Icc 1 m).prod (fun i => i) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i hi _ => by
      simp only [Finset.mem_Icc] at hi; omega)
  have hle2 : (Finset.Icc (m / 2 + 1) m).prod (fun _ => m / 2) ≤
      (Finset.Icc (m / 2 + 1) m).prod (fun i => i) :=
    Finset.prod_le_prod (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)
  rw [Finset.prod_const, Nat.card_Icc] at hle2
  have hexp : m / 2 ≤ m + 1 - (m / 2 + 1) := by omega
  by_cases h0 : m / 2 = 0
  · rw [h0, Nat.pow_zero, hprod]
    exact Nat.factorial_pos m
  · have hpos : 1 ≤ m / 2 := by omega
    exact (Nat.pow_le_pow_right hpos hexp).trans (hle2.trans hle1)

/-- **Theorem 8 ($2^{\Omega(n \log n)}$ form, `main.tex:575-577`)**: For every `n ≥ 16`, any
saturated FDFA characterizing `ωAcceptor.language (michelNBA n)` has size `(m, k)` satisfying
`2 ^ (n * Nat.log 2 n / 200) ≤ max m k`. -/
public theorem fdfa_michel_lower_bound {Q : Type*} {P : Q → Type*}
    [Fintype Q] [∀ q, Fintype (P q)] (n : ℕ) (hn : 16 ≤ n)
    (F : FDFA Q P (Fin (michelParam n + 1)))
    (hsat : F.IsSaturated)
    (hchar : Characterizes F.language (ωAcceptor.language (michelNBA n))) :
    2 ^ (n * Nat.log 2 n / 200) ≤ max F.size.1 F.size.2 := by
  have hfac := fdfa_michel_factorial_lower_bound n (by omega) F hsat hchar
  set M := max F.size.1 F.size.2
  set m := michelParam n
  have hhalf := half_pow_half_le_factorial m
  have hm2_ge3 : 3 ≤ m / 2 := by simp only [m, michelParam]; omega
  have hm2_ne0 : m / 2 ≠ 0 := by omega
  have hlog_le : 2 ^ Nat.log 2 (m / 2) ≤ m / 2 := Nat.pow_log_le_self 2 hm2_ne0
  have hpow2_le : 2 ^ (Nat.log 2 (m / 2) * (m / 2)) ≤ 3 * M ^ 5 := by
    calc 2 ^ (Nat.log 2 (m / 2) * (m / 2))
        = (2 ^ Nat.log 2 (m / 2)) ^ (m / 2) := Nat.pow_mul 2 _ _
      _ ≤ (m / 2) ^ (m / 2) := Nat.pow_le_pow_left hlog_le (m / 2)
      _ ≤ m.factorial := hhalf
      _ ≤ 3 * M ^ 5 := hfac
  have hn_le_8 : n ≤ 8 * (m / 2) := by simp only [m, michelParam]; omega
  have hlog_n_ge4 : 4 ≤ Nat.log 2 n := by
    rw [← Nat.log_pow (by omega : 1 < 2) 4]
    exact Nat.log_mono_right (by omega)
  have hlog_m2_ge1 : 1 ≤ Nat.log 2 (m / 2) := by
    rw [← Nat.log_pow (by omega : 1 < 2) 1]
    exact Nat.log_mono_right (by omega)
  have hlog_rel : Nat.log 2 n ≤ Nat.log 2 (m / 2) + 3 := by
    have hlt_pow : m / 2 < 2 ^ (Nat.log 2 (m / 2) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hlt_n : n < 2 ^ (Nat.log 2 (m / 2) + 4) := by
      calc n ≤ 8 * (m / 2) := hn_le_8
        _ < 8 * 2 ^ (Nat.log 2 (m / 2) + 1) := Nat.mul_lt_mul_of_pos_left hlt_pow (by omega)
        _ = 2 ^ (Nat.log 2 (m / 2) + 4) := by ring
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt_n)
  have h4log : Nat.log 2 n ≤ 4 * Nat.log 2 (m / 2) := by omega
  have h6half : n ≤ 6 * (m / 2) := by simp only [m, michelParam]; omega
  have hprod_ge : n * Nat.log 2 n ≤ 24 * (Nat.log 2 (m / 2) * (m / 2)) := by
    calc n * Nat.log 2 n
        ≤ (6 * (m / 2)) * (4 * Nat.log 2 (m / 2)) := Nat.mul_le_mul h6half h4log
      _ = 24 * (Nat.log 2 (m / 2) * (m / 2)) := by ring
  set E := n * Nat.log 2 n / 200
  have hX_ge : 64 ≤ n * Nat.log 2 n := by nlinarith
  have hexp_le : 5 * E + 2 ≤ Nat.log 2 (m / 2) * (m / 2) := by
    have h24 : 24 * (5 * E + 2) ≤ n * Nat.log 2 n := by
      dsimp only [E]
      omega
    omega
  by_contra hlt
  have hM_lt : M < 2 ^ E := Nat.lt_of_not_ge hlt
  have h3M5_lt : 3 * M ^ 5 < 2 ^ (5 * E + 2) := by
    have hM5 : M ^ 5 < (2 ^ E) ^ 5 := Nat.pow_lt_pow_left hM_lt (by omega)
    calc 3 * M ^ 5 < 4 * (2 ^ E) ^ 5 := by omega
      _ = 2 ^ (5 * E + 2) := by rw [← Nat.pow_mul]; ring
  have hpow_mono : 2 ^ (5 * E + 2) ≤ 2 ^ (Nat.log 2 (m / 2) * (m / 2)) :=
    Nat.pow_le_pow_right (by omega) hexp_le
  omega

end

end Papers.arxiv_1612_08154
