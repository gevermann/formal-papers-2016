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

public import Papers.arxiv_1612_08154.PitermanTree
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Correctness of Piterman Determinization and Expressiveness Bounds

Proves language equivalence `ωAcceptor.language (nbaToDPA B) = ωAcceptor.language B` for
Piterman's $2^{O(n \log n)}$ NBA-to-DPA construction (Piterman 2006) under standard Lean axioms,
and derives:

- **Theorem 5** (`thm:Characterize`, `main.tex:511-513`): saturated FDFAs characterize precisely
  the $\omega$-regular languages (`characterize_omegaRegular_iff`).
- **Proposition 3** (`prop:buchi-to-recurrent`, `main.tex:569-571`): every `n`-state NBA is
  characterized by a saturated FDFA whose leading and progress automata each have at most
  `2^{O(n log n)}` states (`exists_saturated_fdfa_of_nba`).
- **Proposition 4** (`prop:FdfaToDpa`, `main.tex:637-639`): every saturated FDFA of size `(n, k)`
  has an equivalent DPA with `2^{O(n^2 k^3 log(n^2 k^3))}` states (`exists_dpa_of_saturated_fdfa`).
-/

public section

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.ωSequence Filter

/-! ### Correctness of Piterman Determinization -/

section PitermanCorrectness

variable {Q Symbol : Type*}

/-- A finite run segment of `B` on `w[t₁ .. t₂)` from `q₁` to `q₂`. -/
private def HasRunSeg (B : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t₁ t₂ : ℕ) (q₁ q₂ : Q) :
    Prop :=
  ∃ ρ : ℕ → Q, ρ t₁ = q₁ ∧ ρ t₂ = q₂ ∧
    ∀ j, t₁ ≤ j → j < t₂ → B.Tr (ρ j) (w j) (ρ (j + 1))

/-- A finite run segment of `B` on `w[t₁ .. t₂)` from `q₁` to `q₂` visiting `B.accept` at some
position `j` with `t₁ < j ≤ t₂`. -/
private def HasAccSeg (B : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t₁ t₂ : ℕ) (q₁ q₂ : Q) :
    Prop :=
  ∃ ρ : ℕ → Q, ρ t₁ = q₁ ∧ ρ t₂ = q₂ ∧
    (∀ j, t₁ ≤ j → j < t₂ → B.Tr (ρ j) (w j) (ρ (j + 1))) ∧
    ∃ j, t₁ < j ∧ j ≤ t₂ ∧ ρ j ∈ B.accept

private theorem hasRunSeg_refl (B : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t : ℕ) (q : Q) :
    HasRunSeg B w t t q q :=
  ⟨fun _ => q, rfl, rfl, fun _ h1 h2 => by omega⟩

private theorem runSeg_extend_tr {B : NA.Buchi Q Symbol} {w : ωSequence Symbol} {t₁ t₂ : ℕ}
    {q₂ q₃ : Q} {ρ : ℕ → Q} [DecidableEq ℕ] (hρ2 : ρ t₂ = q₂)
    (hρtr : ∀ j, t₁ ≤ j → j < t₂ → B.Tr (ρ j) (w j) (ρ (j + 1)))
    (htr : B.Tr q₂ (w t₂) q₃) :
    ∀ j, t₁ ≤ j → j < t₂ + 1 →
      B.Tr (if j = t₂ + 1 then q₃ else ρ j) (w j) (if j + 1 = t₂ + 1 then q₃ else ρ (j + 1)) := by
  intro j hj1 hj2
  by_cases hjt : j = t₂
  · subst hjt
    simp only [show j ≠ j + 1 by omega, ↓reduceIte, hρ2]
    exact htr
  · have hne1 : j ≠ t₂ + 1 := by omega
    have hne2 : j + 1 ≠ t₂ + 1 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    exact hρtr j hj1 (by omega)

private theorem hasRunSeg_step {B : NA.Buchi Q Symbol} {w : ωSequence Symbol} {t₁ t₂ : ℕ}
    {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂) (hseg : HasRunSeg B w t₁ t₂ q₁ q₂)
    (htr : B.Tr q₂ (w t₂) q₃) :
    HasRunSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  classical
  obtain ⟨ρ, hρ1, hρ2, hρtr⟩ := hseg
  exact ⟨fun j => if j = t₂ + 1 then q₃ else ρ j, by simp [show t₁ ≠ t₂ + 1 by omega, hρ1],
    by simp, runSeg_extend_tr hρ2 hρtr htr⟩

private theorem hasAccSeg_step {B : NA.Buchi Q Symbol} {w : ωSequence Symbol} {t₁ t₂ : ℕ}
    {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂) (hseg : HasAccSeg B w t₁ t₂ q₁ q₂)
    (htr : B.Tr q₂ (w t₂) q₃) :
    HasAccSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  classical
  obtain ⟨ρ, hρ1, hρ2, hρtr, ja, hja1, hja2, hja⟩ := hseg
  exact ⟨fun j => if j = t₂ + 1 then q₃ else ρ j, by simp [show t₁ ≠ t₂ + 1 by omega, hρ1],
    by simp, runSeg_extend_tr hρ2 hρtr htr, ja, hja1, by omega,
    by simp [show ja ≠ t₂ + 1 by omega, hja]⟩

private theorem hasAccSeg_of_runSeg_acc {B : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hle : t₁ ≤ t₂) (hseg : HasRunSeg B w t₁ t₂ q₁ q₂)
    (htr : B.Tr q₂ (w t₂) q₃) (hacc : q₃ ∈ B.accept) :
    HasAccSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  classical
  obtain ⟨ρ, hρ1, hρ2, hρtr⟩ := hseg
  exact ⟨fun j => if j = t₂ + 1 then q₃ else ρ j, by simp [show t₁ ≠ t₂ + 1 by omega, hρ1],
    by simp, runSeg_extend_tr hρ2 hρtr htr, t₂ + 1, by omega, le_rfl, by simpa using hacc⟩

/-- Every state in any label of `(nbaToDPA B).run w t` is reachable from `B.start` along
`w[0 .. t)`. -/
private theorem piterman_label_reachable [Fintype Q] (B : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) :
    ∀ (t : ℕ) (v : Fin (Fintype.card Q)) (q : Q),
      q ∈ ((nbaToDPA B).run w t).1.label v →
      ∃ q₀ ∈ B.start, HasRunSeg B w 0 t q₀ q := by
  intro t
  induction t with
  | zero =>
    intro v q hq
    rw [nbaToDPA_run_zero_val] at hq
    exact ⟨q, mem_pInit_label hq, hasRunSeg_refl B w 0 q⟩
  | succ t ih =>
    intro v q hq
    rw [nbaToDPA_run_succ_val] at hq
    obtain ⟨hj, hq2⟩ := pStep_label_mem_exists hq
    have hq1 := label2_subset_label1 (w t) _ hq2
    obtain ⟨u, qprev, hqprev, htr⟩ := mem_label1_elim hq1
    obtain ⟨q₀, hq₀, hseg⟩ := ih u qprev hqprev
    exact ⟨q₀, hq₀, hasRunSeg_step (Nat.zero_le t) hseg htr⟩

/-- Kőnig's lemma for a sequence of nonempty finite sets `S m ⊆ Q` with backward-total step
relations `R m : Q → Q → Prop`. -/
private theorem konig_finite_levels [Finite Q] (S : ℕ → Set Q) (R : ℕ → Q → Q → Prop)
    (hne : ∀ m, (S m).Nonempty)
    (hback : ∀ m, ∀ q' ∈ S (m + 1), ∃ q ∈ S m, R m q q') :
    ∃ seq : ℕ → Q, (∀ m, seq m ∈ S m) ∧ ∀ m, R m (seq m) (seq (m + 1)) := by
  classical
  let Reach : ℕ → ℕ → Q → Prop := fun m k q =>
    ∃ c : ℕ → Q, c 0 = q ∧ (∀ i ≤ k, c i ∈ S (m + i)) ∧ ∀ i < k, R (m + i) (c i) (c (i + 1))
  have hreach_all : ∀ m k, ∃ q ∈ S m, Reach m k q := by
    intro m k
    induction k generalizing m with
    | zero =>
      obtain ⟨q, hq⟩ := hne m
      exact ⟨q, hq, fun _ => q, rfl, fun i hi => by
        have : i = 0 := Nat.eq_zero_of_le_zero hi; simpa [this] using hq,
        fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨q1, hq1, c, hc0, hcS, hcR⟩ := ih (m + 1)
      obtain ⟨q0, hq0, hR0⟩ := hback m q1 hq1
      refine ⟨q0, hq0, fun i => if i = 0 then q0 else c (i - 1), by simp, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · simpa using hq0
        · have : m + (i + 1) = m + 1 + i := by omega
          simpa [this] using hcS i (by omega)
      · intro i hi
        rcases i with _ | i
        · simpa [hc0] using hR0
        · have : m + (i + 1) = m + 1 + i := by omega
          simpa [this] using hcR i (by omega)
  let Good : ℕ → Q → Prop := fun m q => q ∈ S m ∧ ∀ k, Reach m k q
  have hreach_mono : ∀ {m k₁ k₂ q}, k₁ ≤ k₂ → Reach m k₂ q → Reach m k₁ q := by
    intro m k₁ k₂ q hle ⟨c, h0, hS, hR⟩
    exact ⟨c, h0, fun i hi => hS i (le_trans hi hle), fun i hi => hR i (lt_of_lt_of_le hi hle)⟩
  have hgood0 : ∃ q, Good 0 q := by
    by_contra hno
    push Not at hno
    have hbad : ∀ q : Q, ∃ k, q ∈ S 0 → ¬ Reach 0 k q := fun q => by
      by_cases hq : q ∈ S 0
      · have hng : ¬ Good 0 q := hno q
        simp only [Good, hq, true_and, not_forall] at hng
        obtain ⟨k, hk⟩ := hng
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose K hK using hbad
    let : Fintype Q := Fintype.ofFinite Q
    let M := Finset.univ.sup K
    obtain ⟨q, hq, hreq⟩ := hreach_all 0 M
    exact hK q hq (hreach_mono (Finset.le_sup (f := K) (Finset.mem_univ q)) hreq)
  have hgood_step : ∀ m q, Good m q → ∃ q', Good (m + 1) q' ∧ R m q q' := by
    intro m q ⟨_, hq_all⟩
    by_contra hno
    push Not at hno
    have hbad : ∀ q' : Q, ∃ k, (q' ∈ S (m + 1) ∧ R m q q') → ¬ Reach (m + 1) k q' := fun q' => by
      by_cases hq' : q' ∈ S (m + 1) ∧ R m q q'
      · have hng : ¬ Good (m + 1) q' := fun hg => hno q' hg hq'.2
        simp only [Good, hq'.1, true_and, not_forall] at hng
        obtain ⟨k, hk⟩ := hng
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hq'⟩
    choose K hK using hbad
    let : Fintype Q := Fintype.ofFinite Q
    let M := Finset.univ.sup K
    obtain ⟨c, hc0, hcS, hcR⟩ := hq_all (M + 1)
    have hc1S : c 1 ∈ S (m + 1) := hcS 1 (by omega)
    have hc1R : R m q (c 1) := by simpa [hc0] using hcR 0 (by omega)
    have hreach1 : Reach (m + 1) M (c 1) := by
      refine ⟨fun i => c (i + 1), rfl, ?_, ?_⟩
      · intro i hi
        have : m + 1 + i = m + (i + 1) := by omega
        simpa [this] using hcS (i + 1) (by omega)
      · intro i hi
        have : m + 1 + i = m + (i + 1) := by omega
        simpa [this] using hcR (i + 1) (by omega)
    exact hK (c 1) ⟨hc1S, hc1R⟩
      (hreach_mono (Finset.le_sup (f := K) (Finset.mem_univ (c 1))) hreach1)
  let build : (m : ℕ) → {q : Q // Good m q} :=
    Nat.rec ⟨Classical.choose hgood0, Classical.choose_spec hgood0⟩ fun m prev =>
      let h := hgood_step m prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  refine ⟨fun m => (build m).1, fun m => (build m).2.1, fun m => ?_⟩
  exact (Classical.choose_spec (hgood_step m (build m).1 (build m).2)).2

/-- Direction 1 of Piterman correctness: if `nbaToDPA B` accepts `w`, then `B` accepts `w`. -/
private theorem language_nbaToDPA_mp [Fintype Q] (B : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (nbaToDPA B) w) :
    ωAcceptor.Accepts B w := by
  classical
  rw [ParityDA.accepts_iff_infOcc] at hacc
  set D := nbaToDPA B
  set run := D.run w
  have hrun_succ : ∀ t, (run (t + 1)).1 = pStep B (run t).1 (w t) :=
    nbaToDPA_run_succ_val B w
  have hcol_succ : ∀ t, (run (t + 1)).1.color =
      if (run t).1.size = 0 then 2 * Fintype.card Q + 2 else emittedColor B (run t).1 (w t) :=
    fun t => by rw [hrun_succ t, pStep_color]
  obtain ⟨c, hodd, ⟨s_c, hsc_inf, hsc_col⟩, hmin_c⟩ := hacc
  rw [nbaToDPA_color_eq] at hsc_col
  have hmin_c' : ∀ c' < c, ∀ s ∈ run.infOcc, s.1.color ≠ c' := fun c' hc' s hs =>
    nbaToDPA_color_eq B s ▸ hmin_c c' hc' s hs
  have hinf_freq : ∃ᶠ t in atTop, (run (t + 1)).1.color = c := by
    have hf : ∃ᶠ t in atTop, run t = s_c := hsc_inf
    rw [Filter.frequently_atTop] at hf ⊢
    intro N
    obtain ⟨t, ht, hrt⟩ := hf (N + 1)
    refine ⟨t - 1, by omega, ?_⟩
    have : t - 1 + 1 = t := by omega
    rw [this, hrt]
    exact hsc_col
  have hev_ge : ∀ᶠ t in atTop, c ≤ (run (t + 1)).1.color := by
    rw [Filter.eventually_atTop]
    by_contra hnot
    push Not at hnot
    have hfreq_s : ∃ᶠ t in atTop, run t ∈ {s : PitermanState Q | s.1.color < c} := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨t, ht, hlt⟩ := hnot N
      exact ⟨t + 1, by omega, hlt⟩
    rw [ωSequence.frequently_in_finite_type] at hfreq_s
    obtain ⟨s, hs_lt, hs_inf⟩ := hfreq_s
    exact hmin_c' s.1.color hs_lt s hs_inf rfl
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_ge
  have hSinf : {t | T₀ ≤ t ∧ (run (t + 1)).1.color = c}.Infinite := by
    rw [← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
    intro N
    obtain ⟨t, ht, hct⟩ := Filter.frequently_atTop.mp hinf_freq (max N T₀)
    exact ⟨t, le_trans (le_max_left _ _) ht, le_trans (le_max_right _ _) ht, hct⟩
  obtain ⟨φ, hφ_mono, hφ_range⟩ := ωSequence.strictMono_of_infinite hSinf
  have hφ_ge : ∀ m, T₀ ≤ φ m := fun m =>
    (show φ m ∈ {t | T₀ ≤ t ∧ (run (t + 1)).1.color = c} from hφ_range ▸ Set.mem_range_self m).1
  have hφ_col : ∀ m, (run (φ m + 1)).1.color = c := fun m =>
    (show φ m ∈ {t | T₀ ≤ t ∧ (run (t + 1)).1.color = c} from hφ_range ▸ Set.mem_range_self m).2
  have hne0_φ0 : (run (φ 0)).1.size ≠ 0 := by
    intro h0
    have hc0 := hcol_succ (φ 0)
    simp only [h0, ↓reduceIte, hφ_col 0] at hc0
    obtain ⟨m, rfl⟩ := hodd
    omega
  have hemit_φ0 : emittedColor B (run (φ 0)).1 (w (φ 0)) = c := by
    have := hcol_succ (φ 0)
    simp only [hne0_φ0, ↓reduceIte, hφ_col 0] at this
    exact this.symm
  have hc_ge3 : 3 ≤ c := by
    have h2 : 2 ≤ c := hemit_φ0 ▸ emittedColor_ge_two (B := B) (T := (run (φ 0)).1) (w (φ 0))
    obtain ⟨r, rfl⟩ := hodd
    omega
  set k := (c - 3) / 2
  have hc_eq : c = 2 * k + 3 := by obtain ⟨r, rfl⟩ := hodd; omega
  obtain ⟨hkn, hk_lt_φ0, _, _, _⟩ :=
    green_of_odd_color (run (φ 0)).2 (w (φ 0)) (hemit_φ0.trans hc_eq)
  let kf : Fin (Fintype.card Q) := ⟨k, hkn⟩
  have hstab_all : ∀ t, φ 0 ≤ t →
      k < (run t).1.size ∧
      (∀ i ≤ k, alive1 B (run t).1 (w t) i) ∧
      (∀ j ≤ k, aliveRank B (run t).1 (w t) j = j) ∧
      (run (t + 1)).1.label kf = label2 B (run t).1 (w t) k := by
    intro t ht
    obtain ⟨d, rfl⟩ : ∃ d, t = φ 0 + d := ⟨t - φ 0, by omega⟩
    clear ht
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hcol_ge : 2 * k + 3 ≤ emittedColor B (run (φ 0)).1 (w (φ 0)) := by
        rw [hemit_φ0, hc_eq]
      have hst := stable_of_color_ge (B := B) (w (φ 0)) (k := kf) hk_lt_φ0 hcol_ge
      exact ⟨hk_lt_φ0, hst.1, hst.2.1, (hrun_succ _).symm ▸ hst.2.2.2⟩
    | succ d ih =>
      have hprev_lt : k < (run (φ 0 + d)).1.size := ih.1
      have hprev_ne0 : (run (φ 0 + d)).1.size ≠ 0 := by omega
      have hcol_prev : 2 * k + 3 ≤ emittedColor B (run (φ 0 + d)).1 (w (φ 0 + d)) := by
        have h1 := hT₀ (φ 0 + d) (le_trans (hφ_ge 0) (by omega))
        rw [hcol_succ] at h1
        simp only [hprev_ne0, ↓reduceIte, hc_eq] at h1
        exact h1
      have hk_succ : k < (run (φ 0 + (d + 1))).1.size := by
        rw [show φ 0 + (d + 1) = (φ 0 + d) + 1 by omega, hrun_succ]
        exact (stable_of_color_ge (B := B) (w (φ 0 + d)) (k := kf) hprev_lt hcol_prev).2.2.1
      have hne0_succ : (run (φ 0 + (d + 1))).1.size ≠ 0 := by omega
      have hcol_cur : 2 * k + 3 ≤ emittedColor B (run (φ 0 + (d + 1))).1 (w (φ 0 + (d + 1))) := by
        have h1 := hT₀ (φ 0 + (d + 1)) (le_trans (hφ_ge 0) (by omega))
        rw [hcol_succ] at h1
        simp only [hne0_succ, ↓reduceIte, hc_eq] at h1
        exact h1
      have hst := stable_of_color_ge (B := B) (w (φ 0 + (d + 1))) (k := kf) hk_succ hcol_cur
      exact ⟨hk_succ, hst.1, hst.2.1, (hrun_succ _).symm ▸ hst.2.2.2⟩
  have hstep_k : ∀ t₁ t₂, φ 0 ≤ t₁ → t₁ ≤ t₂ →
      ∀ q' ∈ (run t₂).1.label kf, ∃ q ∈ (run t₁).1.label kf, HasRunSeg B w t₁ t₂ q q' := by
    intro t₁ t₂ ht₁ hle
    obtain ⟨d, rfl⟩ : ∃ d, t₂ = t₁ + d := ⟨t₂ - t₁, by omega⟩
    clear hle
    induction d with
    | zero => exact fun q' hq' => ⟨q', hq', hasRunSeg_refl B w t₁ q'⟩
    | succ d ih =>
      intro q' hq'
      have hst := hstab_all (t₁ + d) (by omega)
      have hq'2 : q' ∈ label2 B (run (t₁ + d)).1 (w (t₁ + d)) k := by
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega] at hq'
        exact hst.2.2.2 ▸ hq'
      have hq'1 : q' ∈ label1 B (run (t₁ + d)).1 (w (t₁ + d)) k :=
        label2_subset_label1 _ _ hq'2
      rw [label1_lt_size _ _ _ hst.1 hkn] at hq'1
      obtain ⟨qprev, hqprev, htr⟩ := mem_stepSet.mp hq'1
      obtain ⟨q, hq, hseg⟩ := ih qprev hqprev
      exact ⟨q, hq, hasRunSeg_step (Nat.le_add_right t₁ d) hseg htr⟩
  have hgreen_seg : ∀ m, ∀ q' ∈ (run (φ (m + 1) + 1)).1.label kf,
      ∃ q ∈ (run (φ m + 1)).1.label kf, HasAccSeg B w (φ m + 1) (φ (m + 1) + 1) q q' := by
    intro m
    have hge_m : φ 0 ≤ φ m := hφ_mono.monotone (Nat.zero_le m)
    have hlt_m : φ m < φ (m + 1) := hφ_mono (Nat.lt_succ_self m)
    have hne0_m : (run (φ m)).1.size ≠ 0 := by have := (hstab_all (φ m) hge_m).1; omega
    have hemit_m : emittedColor B (run (φ m)).1 (w (φ m)) = 2 * k + 3 := by
      have := hcol_succ (φ m)
      simp only [hne0_m, ↓reduceIte, hφ_col m, hc_eq] at this
      exact this.symm
    obtain ⟨_, _, _, _, hno_child_m⟩ := green_of_odd_color (run (φ m)).2 (w (φ m)) hemit_m
    have hchild_acc : ∀ t, φ m + 1 ≤ t → t ≤ φ (m + 1) →
        ∀ c : Fin (Fintype.card Q), (run t).1.parent c = some kf →
        ∀ q' ∈ (run t).1.label c,
          ∃ q ∈ (run (φ m + 1)).1.label kf, HasAccSeg B w (φ m + 1) t q q' := by
      intro t ht1 ht2
      obtain ⟨d, rfl⟩ : ∃ d, t = φ m + 1 + d := ⟨t - (φ m + 1), by omega⟩
      induction d with
      | zero =>
        intro c hc
        rw [Nat.add_zero, hrun_succ] at hc
        exact absurd hc (hno_child_m c)
      | succ d ih =>
        intro c hc q' hq'
        set τ := φ m + 1 + d
        have hst := hstab_all τ (by omega)
        have hsz_ne : (run τ).1.size ≠ 0 := by omega
        have hc' : (pStep B (run τ).1 (w τ)).parent c = some kf := by
          rw [← hrun_succ τ]; exact hc
        have hq'' : q' ∈ (pStep B (run τ).1 (w τ)).label c := by
          rw [← hrun_succ τ]; exact hq'
        obtain ⟨hcl, p₀, hpu, hp₀_alive, hrp₀⟩ := pStep_parent_eq_some (run τ).2 hsz_ne hc'
        rw [pStep_label_of_lt B hsz_ne (w τ) hcl] at hq''
        set u := (aliveList B (run τ).1 (w τ))[c.val]'hcl
        have hp₀k : p₀ = k := by
          have hreq : aliveRank B (run τ).1 (w τ) p₀ = aliveRank B (run τ).1 (w τ) k := by
            rw [hst.2.2.1 k le_rfl]; exact hrp₀
          rw [← aliveList_getElem_rank hp₀_alive, ← aliveList_getElem_rank (hst.2.1 k le_rfl)]
          simp [hreq]
        rw [hp₀k] at hpu
        have hq'1 : q' ∈ label1 B (run τ).1 (w τ) u := label2_subset_label1 _ _ hq''
        rcases parent1Nat_eq_some_cases hkn hpu with
            ⟨hus, hun, hparu⟩ | ⟨hge_u, hu2, hsub_u⟩
        · rw [label1_lt_size _ _ _ hus hun] at hq'1
          obtain ⟨qprev, hqprev, htr⟩ := mem_stepSet.mp hq'1
          obtain ⟨q, hq, hseg⟩ := ih (Nat.le_add_right _ d) (by omega) ⟨u, hun⟩ hparu qprev hqprev
          exact ⟨q, hq, hasAccSeg_step (Nat.le_add_right _ d) hseg htr⟩
        · rw [label1_spawn _ _ _ hge_u hu2 (hsub_u.symm ▸ hkn)] at hq'1
          obtain ⟨hq'step, hq'acc⟩ := mem_accSet.mp hq'1
          obtain ⟨qprev, hqprev, htr⟩ := mem_stepSet.mp hq'step
          have hqprev' : qprev ∈ (run τ).1.label kf := by
            convert hqprev using 2; exact Fin.ext hsub_u.symm
          obtain ⟨q, hq, hseg⟩ :=
            hstep_k (φ m + 1) τ (by omega) (Nat.le_add_right _ d) qprev hqprev'
          exact ⟨q, hq, hasAccSeg_of_runSeg_acc (Nat.le_add_right _ d) hseg htr hq'acc⟩
    set τ := φ (m + 1)
    have hτ_ge : φ 0 ≤ τ := hφ_mono.monotone (Nat.zero_le (m + 1))
    have hst := hstab_all τ hτ_ge
    have hsz_ne : (run τ).1.size ≠ 0 := by omega
    have hemit_τ : emittedColor B (run τ).1 (w τ) = 2 * k + 3 := by
      have h1 := hcol_succ τ
      have h2 : (run (τ + 1)).1.color = 2 * k + 3 := (hφ_col (m + 1)).trans hc_eq
      rw [h2] at h1
      simp only [hsz_ne, ↓reduceIte] at h1
      exact h1.symm
    obtain ⟨_, _, _, hgreen_τ, _⟩ := green_of_odd_color (run τ).2 (w τ) hemit_τ
    intro q' hq'
    have hq'2 : q' ∈ label2 B (run τ).1 (w τ) k := hst.2.2.2 ▸ hq'
    obtain ⟨u, _, hpu, hqu⟩ := ((isGreen1_iff B (run τ).1 (w τ) k).mp hgreen_τ).2.2 q' hq'2
    have hq'1 : q' ∈ label1 B (run τ).1 (w τ) u := label2_subset_label1 _ _ hqu
    rcases parent1Nat_eq_some_cases hkn hpu with
        ⟨hus, hun, hparu⟩ | ⟨hge_u, hu2, hsub_u⟩
    · rw [label1_lt_size _ _ _ hus hun] at hq'1
      obtain ⟨qprev, hqprev, htr⟩ := mem_stepSet.mp hq'1
      obtain ⟨q, hq, hseg⟩ := hchild_acc τ (by omega) le_rfl ⟨u, hun⟩ hparu qprev hqprev
      exact ⟨q, hq, hasAccSeg_step (by omega) hseg htr⟩
    · rw [label1_spawn _ _ _ hge_u hu2 (hsub_u.symm ▸ hkn)] at hq'1
      obtain ⟨hq'step, hq'acc⟩ := mem_accSet.mp hq'1
      obtain ⟨qprev, hqprev, htr⟩ := mem_stepSet.mp hq'step
      have hqprev' : qprev ∈ (run τ).1.label kf := by
        convert hqprev using 2; exact Fin.ext hsub_u.symm
      obtain ⟨q, hq, hseg⟩ := hstep_k (φ m + 1) τ (by omega) (by omega) qprev hqprev'
      exact ⟨q, hq, hasAccSeg_of_runSeg_acc (by omega) hseg htr hq'acc⟩
  have hne_lvl : ∀ m, ((run (φ m + 1)).1.label kf : Set Q).Nonempty := fun m => by
    have hge := hφ_mono.monotone (Nat.zero_le m)
    have hsz_succ : k < (run (φ m + 1)).1.size := (hstab_all (φ m + 1) (by omega)).1
    obtain ⟨q, hq⟩ := (run (φ m + 1)).2.active_nonempty kf hsz_succ
    exact ⟨q, hq⟩
  obtain ⟨seq, hseq_mem, hseq_acc⟩ := konig_finite_levels
    (fun m => ((run (φ m + 1)).1.label kf : Set Q))
    (fun m q₁ q₂ => HasAccSeg B w (φ m + 1) (φ (m + 1) + 1) q₁ q₂)
    hne_lvl hgreen_seg
  obtain ⟨q₀, hq₀_start, ρ₀, hρ₀_0, hρ₀_end, hρ₀_tr⟩ :=
    piterman_label_reachable B w (φ 0 + 1) kf (seq 0) (hseq_mem 0)
  choose ρ_seg hρ_start hρ_end hρ_tr ja hja_gt hja_le hja_acc using hseq_acc
  let ψ : ℕ → ℕ := fun m => φ m + 1
  have hψ_mono : StrictMono ψ := fun a b hab => Nat.add_lt_add_right (hφ_mono hab) 1
  have hseg_eq : ∀ {t m}, ψ m ≤ t → t < ψ (m + 1) → Nat.segment ψ t = m := by
    intro t m h1 h2
    have hge0 : ψ 0 ≤ t := le_trans (hψ_mono.monotone (Nat.zero_le m)) h1
    have hlb := Nat.segment_lower_bound' hψ_mono hge0
    have hub := Nat.segment_upper_bound' hψ_mono hge0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ψ (Nat.segment ψ t + 1) ≤ ψ m := hψ_mono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : ψ (m + 1) ≤ ψ (Nat.segment ψ t) := hψ_mono.monotone (Nat.succ_le_of_lt hgt)
      omega
  let ss : ωSequence Q :=
    ⟨fun t => if t < ψ 0 then ρ₀ t else ρ_seg (Nat.segment ψ t) t⟩
  have hss_at_ψ : ∀ m, ss (ψ m) = seq m := fun m => by
    have hge : ¬(ψ m < ψ 0) := by have := hψ_mono.monotone (Nat.zero_le m); omega
    have hseg := hseg_eq le_rfl (hψ_mono (Nat.lt_succ_self m))
    change (if ψ m < ψ 0 then _ else _) = _
    simp only [hge, ↓reduceIte, hseg]
    exact hρ_start m
  refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
  · have h0lt : 0 < ψ 0 := by simp [ψ]
    have hss0 : ss 0 = ρ₀ 0 := by
      change (if 0 < ψ 0 then ρ₀ 0 else ρ_seg (Nat.segment ψ 0) 0) = ρ₀ 0
      simp only [h0lt, ↓reduceIte]
    rw [hss0, hρ₀_0]
    exact hq₀_start
  · intro t
    by_cases ht : t < ψ 0
    · have hst : ss t = ρ₀ t := by
        change (if t < ψ 0 then _ else _) = _; simp only [ht, ↓reduceIte]
      by_cases ht1 : t + 1 < ψ 0
      · have hst1 : ss (t + 1) = ρ₀ (t + 1) := by
          change (if t + 1 < ψ 0 then _ else _) = _; simp only [ht1, ↓reduceIte]
        rw [hst, hst1]
        exact hρ₀_tr t (Nat.zero_le t) ht
      · have hteq : t + 1 = ψ 0 := by omega
        have hst1 : ss (t + 1) = seq 0 := hteq ▸ hss_at_ψ 0
        have hψ0 : ψ 0 = φ 0 + 1 := rfl
        rw [hst, hst1, ← hρ₀_end, ← hψ0, ← hteq]
        exact hρ₀_tr t (Nat.zero_le t) ht
    · have hge : ψ 0 ≤ t := Nat.le_of_not_lt ht
      set m := Nat.segment ψ t
      have hlb : ψ m ≤ t := Nat.segment_lower_bound' hψ_mono hge
      have hub : t < ψ (m + 1) := Nat.segment_upper_bound' hψ_mono hge
      have hst : ss t = ρ_seg m t := by
        change (if t < ψ 0 then _ else _) = _
        simp only [ht, ↓reduceIte, show Nat.segment ψ t = m from rfl]
      by_cases hnext : t + 1 = ψ (m + 1)
      · have hst1 : ss (t + 1) = seq (m + 1) := hnext ▸ hss_at_ψ (m + 1)
        have hψm1 : ψ (m + 1) = φ (m + 1) + 1 := rfl
        rw [hst, hst1, ← hρ_end m, ← hψm1, ← hnext]
        exact hρ_tr m t hlb hub
      · have hge1 : ¬(t + 1 < ψ 0) := by omega
        have hseg1 : Nat.segment ψ (t + 1) = m := hseg_eq (by omega) (by omega)
        have hst1 : ss (t + 1) = ρ_seg m (t + 1) := by
          change (if t + 1 < ψ 0 then _ else _) = _
          simp only [hge1, ↓reduceIte, hseg1]
        rw [hst, hst1]
        exact hρ_tr m t hlb hub
  · rw [Filter.frequently_atTop]
    intro N
    refine ⟨ja N, ?_, ?_⟩
    · have h1 := hja_gt N
      have h2 : N ≤ φ N := hφ_mono.id_le N
      omega
    · have hgt := hja_gt N
      have hle := hja_le N
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hψN1 : ψ (N + 1) = φ (N + 1) + 1 := rfl
        rw [heq, ← hψN1, hss_at_ψ (N + 1), ← hρ_end N, ← heq]
        exact hja_acc N
      · have hge1 : ¬(ja N < ψ 0) := by
          have h0N : ψ 0 ≤ ψ N := hψ_mono.monotone (Nat.zero_le N)
          have hψN : ψ N = φ N + 1 := rfl
          omega
        have hseg := hseg_eq (le_of_lt hgt) hlt
        have hss_ja : ss (ja N) = ρ_seg N (ja N) := by
          change (if ja N < ψ 0 then ρ₀ (ja N) else ρ_seg (Nat.segment ψ (ja N)) (ja N)) = _
          simp only [hge1, ↓reduceIte, hseg]
        rw [hss_ja]
        exact hja_acc N

/-- Direction 2 of Piterman correctness: if `B` accepts `w`, then `nbaToDPA B` accepts `w`. -/
private theorem language_nbaToDPA_mpr [Fintype Q] (B : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (hacc : ωAcceptor.Accepts B w) :
    ωAcceptor.Accepts (nbaToDPA B) w := by
  classical
  rw [ParityDA.accepts_iff_infOcc]
  set D := nbaToDPA B
  set run := D.run w
  have hrun_succ : ∀ t, (run (t + 1)).1 = pStep B (run t).1 (w t) :=
    nbaToDPA_run_succ_val B w
  have hcol_succ : ∀ t, (run (t + 1)).1.color =
      if (run t).1.size = 0 then 2 * Fintype.card Q + 2 else emittedColor B (run t).1 (w t) :=
    fun t => by rw [hrun_succ t, pStep_color]
  obtain ⟨r, hrun, hfreq⟩ := hacc
  set n := Fintype.card Q
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨r 0⟩
  by_contra hrej
  have hroot_mem : ∀ t, 0 < (run t).1.size ∧ r t ∈ (run t).1.label ⟨0, hn_pos⟩ := by
    intro t
    induction t with
    | zero =>
      rw [nbaToDPA_run_zero_val]
      exact pInit_of_nonempty B hrun.start hn_pos
    | succ t ih =>
      have h0_alive : alive1 B (run t).1 (w t) 0 := (alive1_iff _ _ _ _).mpr <| by
        refine ⟨by omega, ?_, ?_⟩
        · rw [label2_root (run t).2 (w t) ih.1, label1_lt_size _ _ _ ih.1 hn_pos]
          exact ⟨r (t + 1), mem_stepSet.mpr ⟨r t, ih.2, hrun.trans t⟩⟩
        · rintro ⟨g, hg, _⟩
          have := isProperAncNat_lt (fun _ _ h => parent1Nat_lt (run t).2 h) hg
          omega
      have h0_rank : aliveRank B (run t).1 (w t) 0 = 0 :=
        aliveRank_eq_self_iff.mpr fun _ hi => by omega
      have h0_lt : 0 < (aliveList B (run t).1 (w t)).length := by
        have := aliveRank_lt_len h0_alive; rwa [h0_rank] at this
      have h0_get : (aliveList B (run t).1 (w t))[0]'h0_lt = 0 := by
        have := aliveList_getElem_rank h0_alive; simpa only [h0_rank] using this
      have hsz_ne : (run t).1.size ≠ 0 := by omega
      refine ⟨by rw [hrun_succ, pStep_size_of_ne_zero B hsz_ne]; exact h0_lt, ?_⟩
      rw [hrun_succ, pStep_label_of_lt B hsz_ne (w t) h0_lt, h0_get,
        label2_root (run t).2 (w t) ih.1, label1_lt_size _ _ _ ih.1 hn_pos]
      exact mem_stepSet.mpr ⟨r t, ih.2, hrun.trans t⟩
  have hnot_inf_green : ∀ (v : Fin n) (T₁ : ℕ),
      (∀ t ≥ T₁, v.val < (run t).1.size ∧ r t ∈ (run t).1.label v ∧
        ∀ i ≤ v.val, alive1 B (run t).1 (w t) i) →
      ∃ T₂ ≥ T₁, ∀ t ≥ T₂, ¬ isGreen1 B (run t).1 (w t) v.val := by
    intro v T₁ hstab
    by_contra hinf
    push Not at hinf
    have hfreq_le : ∃ᶠ t in atTop, (run (t + 1)).1.color ≤ 2 * v.val + 3 := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨t, ht, hg⟩ := hinf (max N T₁) (le_max_right N T₁)
      have htT₁ : T₁ ≤ t := le_trans (le_max_right _ _) ht
      have hsz_ne : (run t).1.size ≠ 0 := by have := (hstab t htT₁).1; omega
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      rw [hcol_succ]
      simp only [hsz_ne, ↓reduceIte]
      exact emittedColor_le_of_green (hstab t htT₁).1 ((hstab t htT₁).2.2 v.val le_rfl) hg
    have hodd_le : ∀ t ≥ T₁, (run (t + 1)).1.color ≤ 2 * v.val + 3 →
        Odd (run (t + 1)).1.color := by
      intro t ht hle
      have hsz_ne : (run t).1.size ≠ 0 := by have := (hstab t ht).1; omega
      rw [hcol_succ] at hle ⊢
      simp only [hsz_ne, ↓reduceIte] at hle ⊢
      exact odd_emittedColor_of_le (hstab t ht).2.2 hle
    have hinf_nonempty : (run.infOcc).Nonempty := by
      have hfreq_univ : ∃ᶠ t in atTop, run t ∈ (Set.univ : Set (PitermanState Q)) :=
        Filter.Frequently.of_forall fun _ => Set.mem_univ _
      rw [ωSequence.frequently_in_finite_type] at hfreq_univ
      obtain ⟨s, _, hs⟩ := hfreq_univ
      exact ⟨s, hs⟩
    let colorsInf : Finset ℕ :=
      (Finset.univ.filter fun s : PitermanState Q => s ∈ run.infOcc).image (fun s => s.1.color)
    have hci_ne : colorsInf.Nonempty := by
      obtain ⟨s, hs⟩ := hinf_nonempty
      exact ⟨s.1.color, Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, rfl⟩⟩
    set c := colorsInf.min' hci_ne
    have hc_mem : ∃ s ∈ run.infOcc, s.1.color = c := by
      obtain ⟨s, hs, hsc⟩ := Finset.mem_image.mp (Finset.min'_mem colorsInf hci_ne)
      exact ⟨s, (Finset.mem_filter.mp hs).2, hsc⟩
    have hc_min : ∀ c' < c, ∀ s ∈ run.infOcc, s.1.color ≠ c' := by
      intro c' hc' s hs hsc
      have hmem : c' ∈ colorsInf := Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, hsc⟩
      have := Finset.min'_le colorsInf c' hmem
      omega
    have hc_le : c ≤ 2 * v.val + 3 := by
      have hfreq_s : ∃ᶠ t in atTop, run t ∈ {s : PitermanState Q | s.1.color ≤ 2 * v.val + 3} := by
        rw [Filter.frequently_atTop] at hfreq_le ⊢
        intro N
        obtain ⟨t, ht, hle⟩ := hfreq_le N
        exact ⟨t + 1, by omega, hle⟩
      rw [ωSequence.frequently_in_finite_type] at hfreq_s
      obtain ⟨s, hs_le, hs_inf⟩ := hfreq_s
      have hmem : s.1.color ∈ colorsInf := Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_inf⟩, rfl⟩
      exact le_trans (Finset.min'_le colorsInf s.1.color hmem) hs_le
    have hc_odd : Odd c := by
      obtain ⟨s, hs_inf, hsc⟩ := hc_mem
      obtain ⟨t, ht, hrt⟩ := Filter.frequently_atTop.mp hs_inf (T₁ + 1)
      have ht1 : T₁ ≤ t - 1 := by omega
      have hEq : t - 1 + 1 = t := by omega
      have hcol_eq : (run (t - 1 + 1)).1.color = c := by rw [hEq, hrt, hsc]
      rw [← hcol_eq]
      exact hodd_le (t - 1) ht1 (hcol_eq.symm ▸ hc_le)
    refine hrej ⟨c, hc_odd, ?_, ?_⟩
    · obtain ⟨s, hs, hsc⟩ := hc_mem
      exact ⟨s, hs, (nbaToDPA_color_eq B s).trans hsc⟩
    · intro c' hc' s hs
      rw [nbaToDPA_color_eq B s]
      exact hc_min c' hc' s hs
  have hstep_node : ∀ (v : Fin n) (T₁ : ℕ),
      (∀ t ≥ T₁, v.val < (run t).1.size ∧ r t ∈ (run t).1.label v ∧
        ∀ i ≤ v.val, alive1 B (run t).1 (w t) i) →
      ∃ (u : Fin n) (T₃ : ℕ), v.val < u.val ∧
        ∀ t ≥ T₃, u.val < (run t).1.size ∧ r t ∈ (run t).1.label u ∧
          ∀ i ≤ u.val, alive1 B (run t).1 (w t) i := by
    intro v T₁ hstab
    obtain ⟨T₂, hT₂_ge, hno_green⟩ := hnot_inf_green v T₁ hstab
    have hno_anc_green : ∀ t ≥ T₂, ∀ g, IsAncNat (parent1Nat (run t).1) g v.val →
        ¬ isGreen1 B (run t).1 (w t) g := by
      intro t ht g hg hgreen
      cases hg with
      | refl => exact hno_green t ht hgreen
      | step hp hanc =>
        exact ((alive1_iff _ _ _ _).mp ((hstab t (le_trans hT₂_ge ht)).2.2 v.val le_rfl)).2.2
          ⟨g, isProperAncNat_iff.mpr ⟨_, hp, hanc⟩, hgreen⟩
    obtain ⟨t_acc1, ht_acc1, hacc_r⟩ := Filter.frequently_atTop.mp hfreq (T₂ + 1)
    set t_acc := t_acc1 - 1
    have ht_acc_ge : T₂ ≤ t_acc := by omega
    have ht_acc_eq : t_acc + 1 = t_acc1 := by omega
    have hv_stay : ∀ t ≥ T₂,
        aliveRank B (run t).1 (w t) v.val = v.val ∧
        (run (t + 1)).1.label v = label2 B (run t).1 (w t) v.val := by
      intro t ht
      have hs := hstab t (le_trans hT₂_ge ht)
      have hrank_v : aliveRank B (run t).1 (w t) v.val = v.val :=
        aliveRank_eq_self_iff.mpr fun i hi => hs.2.2 i (le_of_lt hi)
      have hv_lt_L : v.val < (aliveList B (run t).1 (w t)).length := by
        have := aliveRank_lt_len (hs.2.2 v.val le_rfl); rwa [hrank_v] at this
      have hv_get : (aliveList B (run t).1 (w t))[v.val]'hv_lt_L = v.val := by
        have := aliveList_getElem_rank (hs.2.2 v.val le_rfl)
        simpa only [hrank_v] using this
      have hsz_ne : (run t).1.size ≠ 0 := by omega
      exact ⟨hrank_v, by
        rw [hrun_succ, pStep_label_of_lt B hsz_ne (w t) hv_lt_L, hv_get]⟩
    have hchild_prop : ∀ t ≥ T₂, ∀ c < 2 * (run t).1.size,
        parent1Nat (run t).1 c = some v.val →
        r (t + 1) ∈ label1 B (run t).1 (w t) c →
        ∃ u : Fin n, u.val ≤ c ∧
          u.val < (run (t + 1)).1.size ∧
          (run (t + 1)).1.parent u = some v ∧
          r (t + 1) ∈ (run (t + 1)).1.label u ∧
          ∃ c' ≤ c, alive1 B (run t).1 (w t) c' ∧ aliveRank B (run t).1 (w t) c' = u.val := by
      intro t ht c hc_lt hpc hrc
      have hs := hstab t (le_trans hT₂_ge ht)
      have hrv2 : r (t + 1) ∈ label2 B (run t).1 (w t) v.val := by
        rw [← (hv_stay t ht).2]
        exact (hstab (t + 1) (by omega)).2.1
      obtain ⟨c', hc'_le, hc'_lt, hpc', hrc'⟩ :=
        exists_child_le_mem_label2 (run t).2 (w t) hc_lt hpc hrv2 hrc
      have hc'_alive : alive1 B (run t).1 (w t) c' := (alive1_iff _ _ _ _).mpr <| by
        refine ⟨hc'_lt, ⟨r (t + 1), hrc'⟩, ?_⟩
        rintro ⟨g, hprop, hg⟩
        obtain ⟨gp, hgp, hanc⟩ := isProperAncNat_iff.mp hprop
        rw [hpc'] at hgp
        injection hgp with hgp_eq
        subst hgp_eq
        exact hno_anc_green t ht g hanc hg
      have hr_lt_L : aliveRank B (run t).1 (w t) c' < (aliveList B (run t).1 (w t)).length :=
        aliveRank_lt_len hc'_alive
      have hr_lt_n : aliveRank B (run t).1 (w t) c' < n :=
        lt_of_lt_of_le hr_lt_L (aliveList_length_le (run t).2 (w t))
      let u : Fin n := ⟨aliveRank B (run t).1 (w t) c', hr_lt_n⟩
      have hsz_ne : (run t).1.size ≠ 0 := by omega
      have hget_u : (aliveList B (run t).1 (w t))[u.val]'hr_lt_L = c' :=
        aliveList_getElem_rank hc'_alive
      refine ⟨u, le_trans (aliveRank_le _ _ _ c') hc'_le, ?_, ?_, ?_, c', hc'_le, hc'_alive, rfl⟩
      · rw [hrun_succ, pStep_size_of_ne_zero B hsz_ne]; exact hr_lt_L
      · rw [hrun_succ, pStep_parent_of_lt B hsz_ne (w t) hr_lt_L, hget_u, hpc']
        have hvn : v.val < Fintype.card Q := v.isLt
        simp only [(hv_stay t ht).1, hvn, ↓reduceDIte]
        rfl
      · rw [hrun_succ, pStep_label_of_lt B hsz_ne (w t) hr_lt_L, hget_u]
        exact hrc'
    have hex_init : ∃ u : Fin n, u.val < (run (t_acc + 1)).1.size ∧
        (run (t_acc + 1)).1.parent u = some v ∧ r (t_acc + 1) ∈ (run (t_acc + 1)).1.label u := by
      have hs := hstab t_acc (le_trans hT₂_ge ht_acc_ge)
      set c := (run t_acc).1.size + v.val
      have hc_lt : c < 2 * (run t_acc).1.size := by omega
      have hc_ge : ¬(c < (run t_acc).1.size) := by omega
      have hpc : parent1Nat (run t_acc).1 c = some v.val := by
        rw [parent1Nat_spawn _ hc_ge hc_lt]
        simp [c]
      have hrc : r (t_acc + 1) ∈ label1 B (run t_acc).1 (w t_acc) c := by
        have hsub : c - (run t_acc).1.size = v.val := by omega
        rw [label1_spawn _ _ _ hc_ge hc_lt (hsub.symm ▸ v.isLt)]
        refine mem_accSet.mpr ⟨mem_stepSet.mpr ⟨r t_acc, ?_, hrun.trans t_acc⟩, ?_⟩
        · convert hs.2.1 using 2; exact Fin.ext hsub
        · rwa [ht_acc_eq]
      obtain ⟨u, _, h1, h2, h3, _⟩ := hchild_prop t_acc ht_acc_ge c hc_lt hpc hrc
      exact ⟨u, h1, h2, h3⟩
    have htrack_step : ∀ (d : ℕ) (u : Fin n),
        u.val < (run (t_acc + 1 + d)).1.size →
        (run (t_acc + 1 + d)).1.parent u = some v →
        r (t_acc + 1 + d) ∈ (run (t_acc + 1 + d)).1.label u →
        ∃ u' : Fin n, u'.val ≤ u.val ∧
          u'.val < (run (t_acc + 1 + (d + 1))).1.size ∧
          (run (t_acc + 1 + (d + 1))).1.parent u' = some v ∧
          r (t_acc + 1 + (d + 1)) ∈ (run (t_acc + 1 + (d + 1))).1.label u' ∧
          ∃ c' ≤ u.val, alive1 B (run (t_acc + 1 + d)).1 (w (t_acc + 1 + d)) c' ∧
            aliveRank B (run (t_acc + 1 + d)).1 (w (t_acc + 1 + d)) c' = u'.val := by
      intro d u hu_sz hu_par hu_mem
      set t := t_acc + 1 + d
      have ht_ge : T₂ ≤ t := by omega
      have hpu : parent1Nat (run t).1 u.val = some v.val := by
        rw [parent1Nat_lt_size _ hu_sz u.isLt, hu_par]; rfl
      have hru : r (t + 1) ∈ label1 B (run t).1 (w t) u.val := by
        rw [label1_lt_size _ _ _ hu_sz u.isLt]
        exact mem_stepSet.mpr ⟨r t, hu_mem, hrun.trans t⟩
      exact hchild_prop t ht_ge u.val (by omega) hpu hru
    let uTrack : (d : ℕ) →
        {u : Fin n // u.val < (run (t_acc + 1 + d)).1.size ∧
          (run (t_acc + 1 + d)).1.parent u = some v ∧
          r (t_acc + 1 + d) ∈ (run (t_acc + 1 + d)).1.label u} :=
      Nat.rec ⟨Classical.choose hex_init, Classical.choose_spec hex_init⟩ fun d prev =>
        let h := htrack_step d prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.1,
          (Classical.choose_spec h).2.2.1, (Classical.choose_spec h).2.2.2.1⟩
    have hu_anti : ∀ d, (uTrack (d + 1)).1.val ≤ (uTrack d).1.val := fun d =>
      (Classical.choose_spec (htrack_step d (uTrack d).1 (uTrack d).2.1
        (uTrack d).2.2.1 (uTrack d).2.2.2)).1
    have hmin_ex : ∃ d₀, ∀ d ≥ d₀, (uTrack d).1.val = (uTrack d₀).1.val := by
      let S : Set ℕ := Set.range (fun d => (uTrack d).1.val)
      have hSne : ∃ m, m ∈ S := ⟨(uTrack 0).1.val, 0, rfl⟩
      set m₀ := Nat.find hSne
      obtain ⟨d₀, hd₀⟩ := Nat.find_spec hSne
      have hm₀_eq : (uTrack d₀).1.val = m₀ := hd₀
      refine ⟨d₀, fun d hd => ?_⟩
      have hle : (uTrack d).1.val ≤ (uTrack d₀).1.val := by
        obtain ⟨k, rfl⟩ : ∃ k, d = d₀ + k := ⟨d - d₀, by omega⟩
        clear hd
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (hu_anti (d₀ + k)) ih
      have hge : m₀ ≤ (uTrack d).1.val := Nat.find_min' hSne ⟨d, rfl⟩
      omega
    obtain ⟨d₀, hd₀⟩ := hmin_ex
    set u := (uTrack d₀).1
    have hvu : v.val < u.val := (run (t_acc + 1 + d₀)).2.parent_lt u v (uTrack d₀).2.2.1
    refine ⟨u, t_acc + 1 + d₀, hvu, fun t ht => ?_⟩
    set d := t - (t_acc + 1)
    have hd_ge : d₀ ≤ d := by omega
    have ht_eq : t_acc + 1 + d = t := by omega
    have hu_eq : (uTrack d).1 = u := Fin.ext (hd₀ d hd_ge)
    have hu_succ_eq : (uTrack (d + 1)).1 = u := Fin.ext (hd₀ (d + 1) (by omega))
    have hspec := Classical.choose_spec
      (htrack_step d (uTrack d).1 (uTrack d).2.1 (uTrack d).2.2.1 (uTrack d).2.2.2)
    obtain ⟨c', hc'_le, hc'_alive, hc'_rank⟩ := hspec.2.2.2.2
    have hu_val_eq : (uTrack d).1.val = u.val := congrArg Fin.val hu_eq
    have hu1_val_eq : (Classical.choose (htrack_step d (uTrack d).1 (uTrack d).2.1
        (uTrack d).2.2.1 (uTrack d).2.2.2)).val = u.val := congrArg Fin.val hu_succ_eq
    rw [hu_val_eq] at hc'_le
    rw [hu1_val_eq] at hc'_rank
    have hc'_eq_u : c' = u.val := by
      have hle := aliveRank_le B (run (t_acc + 1 + d)).1 (w (t_acc + 1 + d)) c'
      omega
    subst hc'_eq_u
    have hall_lt : ∀ i < u.val, alive1 B (run (t_acc + 1 + d)).1 (w (t_acc + 1 + d)) i :=
      aliveRank_eq_self_iff.mp hc'_rank
    have hall_le : ∀ i ≤ u.val, alive1 B (run (t_acc + 1 + d)).1 (w (t_acc + 1 + d)) i := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hc'_alive
      · exact hall_lt i hlt
    rw [← ht_eq]
    exact ⟨hu_eq ▸ (uTrack d).2.1, hu_eq ▸ (uTrack d).2.2.2, hall_le⟩
  have hiter : ∀ k, ∃ (v : Fin n) (T₁ : ℕ), k ≤ v.val ∧
      ∀ t ≥ T₁, v.val < (run t).1.size ∧ r t ∈ (run t).1.label v ∧
        ∀ i ≤ v.val, alive1 B (run t).1 (w t) i := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨0, hn_pos⟩, 0, Nat.zero_le _, fun t _ => ?_⟩
      refine ⟨(hroot_mem t).1, (hroot_mem t).2, fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rw [alive1_iff]
      refine ⟨by have := (hroot_mem t).1; omega, ?_, ?_⟩
      · rw [label2_root (run t).2 (w t) (hroot_mem t).1,
          label1_lt_size _ _ _ (hroot_mem t).1 hn_pos]
        exact ⟨r (t + 1), mem_stepSet.mpr ⟨r t, (hroot_mem t).2, hrun.trans t⟩⟩
      · rintro ⟨g, hg, _⟩
        have := isProperAncNat_lt (fun _ _ h => parent1Nat_lt (run t).2 h) hg
        omega
    | succ k ih =>
      obtain ⟨v, T₁, hkv, hstab⟩ := ih
      obtain ⟨u, T₃, hvu, hstab'⟩ := hstep_node v T₁ hstab
      exact ⟨u, T₃, by omega, hstab'⟩
  obtain ⟨v, _, hnv, _⟩ := hiter n
  exact absurd hnv (not_le_of_gt v.isLt)

/-- **Piterman's Determinization Theorem (`Piterman 2006`, cited at `main.tex:567, 635`)**:
`nbaToDPA B` accepts the exact same $\omega$-language as `B`. -/
theorem language_nbaToDPA [Fintype Q] (B : NA.Buchi Q Symbol) :
    ωAcceptor.language (nbaToDPA B) = ωAcceptor.language B := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωAcceptor.mem_language, ωAcceptor.mem_language]
  exact ⟨language_nbaToDPA_mp B w, language_nbaToDPA_mpr B w⟩

end PitermanCorrectness

/-! ### Theorem 5, Proposition 3, and Proposition 4 -/

section MainResults

universe u v

variable {Symbol : Type*}

private theorem succ_le_two_pow_log_succ (n : ℕ) :
    n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
  Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n)

/-- **Theorem 5 (Direction 2, `thm:Characterize`, `main.tex:511-513`)**:
every $\omega$-regular language is characterized by a finite saturated FDFA. -/
theorem exists_saturated_fdfa_characterizing_omegaRegular {L : ωLanguage Symbol}
    (hL : L.IsRegular) :
    ∃ (Q : Type) (_ : Fintype Q) (P : Q → Type) (_ : ∀ q, Fintype (P q))
      (F : FDFA Q P Symbol), F.IsSaturated ∧ Characterizes F.language L := by
  obtain ⟨State, hfin, B, hB⟩ := ωLanguage.isRegular_iff.mp hL
  let : Fintype State := Fintype.ofFinite State
  let D := nbaToDPA B
  let F := dpaToFDFA D
  refine ⟨PitermanState State, inferInstance, fun _ => PitermanState State × Fin D.colors,
    fun _ => inferInstance, F, isSaturated_dpaToFDFA D, ?_⟩
  rw [← hB, ← language_nbaToDPA B]
  exact characterizes_dpaToFDFA D

/-- **Theorem 5 (`thm:Characterize`, `main.tex:511-513`)**:
every saturated finite FDFA characterizes an $\omega$-regular language, and every
$\omega$-regular language is characterized by some saturated finite FDFA. -/
theorem characterize_omegaRegular_iff {Symbol : Type} :
    (∀ (Q : Type) [Finite Q] (P : Q → Type) [∀ q, Finite (P q)] (F : FDFA Q P Symbol),
      F.IsSaturated → ∃ L : ωLanguage Symbol, L.IsRegular ∧ Characterizes F.language L) ∧
    (∀ L : ωLanguage Symbol, L.IsRegular →
      ∃ (Q : Type) (_ : Fintype Q) (P : Q → Type) (_ : ∀ q, Fintype (P q))
        (F : FDFA Q P Symbol), F.IsSaturated ∧ Characterizes F.language L) :=
  ⟨fun _ _ _ _ F hsat => exists_omegaRegular_characterized_by_saturated_fdfa F hsat,
   fun _ hL => exists_saturated_fdfa_characterizing_omegaRegular hL⟩

/-- **Proposition 3 (`prop:buchi-to-recurrent`, `main.tex:569-571`)**:
for every finite-state NBA `B` with `n ≥ 1` states, there is a saturated FDFA characterizing
`⟦B⟧` whose leading automaton and progress automata each have at most
`2^(7 * n * (Nat.log 2 n + 1))` states (`2^{O(n log n)}`). -/
theorem exists_saturated_fdfa_of_nba {Q : Type u} [Fintype Q] (B : NA.Buchi Q Symbol)
    (hn : 1 ≤ Fintype.card Q) :
    ∃ (Q' : Type u) (_ : Fintype Q') (P' : Q' → Type u) (_ : ∀ q, Fintype (P' q))
      (F : FDFA Q' P' Symbol),
      F.IsSaturated ∧
      Characterizes F.language (ωAcceptor.language B) ∧
      F.size.1 ≤ 2 ^ (7 * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1)) ∧
      F.size.2 ≤ 2 ^ (7 * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1)) := by
  let D := nbaToDPA B
  let F := dpaToFDFA D
  set n := Fintype.card Q
  set L := Nat.log 2 n + 1
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hpow_n1 : n + 1 ≤ 2 ^ L := succ_le_two_pow_log_succ n
  have h2n2 : 2 * n + 2 ≤ 2 ^ (L + 1) := by
    calc 2 * n + 2 = 2 * (n + 1) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 hpow_n1
      _ = 2 ^ (L + 1) := by rw [Nat.pow_succ 2 L, Nat.mul_comm]
  have hcardD : Fintype.card (PitermanState Q) ≤ (2 * n + 2) * (n + 1) ^ (2 * n + 1) :=
    card_pitermanState_le
  have hbound2 : (2 * n + 2) * Fintype.card (PitermanState Q) ≤ 2 ^ (7 * n * L) := by
    calc (2 * n + 2) * Fintype.card (PitermanState Q)
        ≤ (2 * n + 2) * ((2 * n + 2) * (n + 1) ^ (2 * n + 1)) :=
          Nat.mul_le_mul_left _ hcardD
      _ ≤ 2 ^ (L + 1) * (2 ^ (L + 1) * (2 ^ L) ^ (2 * n + 1)) :=
          Nat.mul_le_mul h2n2 (Nat.mul_le_mul h2n2 (Nat.pow_le_pow_left hpow_n1 _))
      _ = 2 ^ ((L + 1) + (L + 1) + L * (2 * n + 1)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; ring
      _ ≤ 2 ^ (7 * n * L) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : L * (2 * n + 1) = 2 * n * L + L := by ring
          have h2 : 5 * L ≤ 5 * n * L := by nlinarith
          have h3 : 7 * n * L = 2 * n * L + 5 * n * L := by ring
          omega
  have hsz := size_dpaToFDFA D
  have hF1 : F.size.1 = Fintype.card (PitermanState Q) := congrArg Prod.fst hsz
  have hF2 : F.size.2 = (2 * n + 2) * Fintype.card (PitermanState Q) := by
    have h2 : F.size.2 = D.colors * Fintype.card (PitermanState Q) := congrArg Prod.snd hsz
    rw [h2, nbaToDPA_colors B]
  have hF1_le : F.size.1 ≤ 2 ^ (7 * n * L) := by
    rw [hF1]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * n + 2)) hbound2
  have hF2_le : F.size.2 ≤ 2 ^ (7 * n * L) := by
    rw [hF2]; exact hbound2
  refine ⟨PitermanState Q, inferInstance, fun _ => PitermanState Q × Fin D.colors,
    fun _ => inferInstance, F, isSaturated_dpaToFDFA D, ?_, hF1_le, hF2_le⟩
  rw [← language_nbaToDPA B]
  exact characterizes_dpaToFDFA D

/-- **Proposition 4 (`prop:FdfaToDpa`, `main.tex:637-639`)**:
for every saturated FDFA `F` of size `(n, k)` (`1 ≤ n, 1 ≤ k`), letting `N = 3 * n^2 * k^3`,
there exists a DPA `D` with at most `2^(5 * N * (Nat.log 2 N + 1))` states
(`2^{O(n^2 k^3 log(n^2 k^3))}`) whose language is characterized by `F`. -/
theorem exists_dpa_of_saturated_fdfa {Q : Type u} {P : Q → Type v}
    [Fintype Q] [∀ q, Fintype (P q)] (F : FDFA Q P Symbol) (hsat : F.IsSaturated)
    (hn : 1 ≤ F.size.1) (hk : 1 ≤ F.size.2) :
    let N := 3 * F.size.1 ^ 2 * F.size.2 ^ 3
    ∃ (State : Type (max u v)) (_ : Fintype State) (D : ParityDA State Symbol),
      Characterizes F.language (ωAcceptor.language D) ∧
      Fintype.card State ≤ 2 ^ (5 * N * (Nat.log 2 N + 1)) := by
  classical
  set N := 3 * F.size.1 ^ 2 * F.size.2 ^ 3
  have hN1 : 1 ≤ N :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by nlinarith)) (Nat.one_le_pow 3 _ hk)
  let B := fdfaToNBA F
  let D := nbaToDPA B
  set m := Fintype.card (FDFAToNBAState F)
  have hm_le : m ≤ N := card_fdfaToNBA_le_three_mul F hn hk
  set L := Nat.log 2 N + 1
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hpow_N1 : N + 1 ≤ 2 ^ L := succ_le_two_pow_log_succ N
  have h2N2 : 2 * N + 2 ≤ 2 ^ (L + 1) := by
    calc 2 * N + 2 = 2 * (N + 1) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 hpow_N1
      _ = 2 ^ (L + 1) := by rw [Nat.pow_succ 2 L, Nat.mul_comm]
  have hcard : Fintype.card (PitermanState (FDFAToNBAState F)) ≤ 2 ^ (5 * N * L) := by
    calc Fintype.card (PitermanState (FDFAToNBAState F))
        ≤ (2 * m + 2) * (m + 1) ^ (2 * m + 1) := card_pitermanState_le
      _ ≤ (2 * N + 2) * (N + 1) ^ (2 * N + 1) := by
          apply Nat.mul_le_mul (by omega)
          exact le_trans (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ (L + 1) * (2 ^ L) ^ (2 * N + 1) :=
          Nat.mul_le_mul h2N2 (Nat.pow_le_pow_left hpow_N1 _)
      _ = 2 ^ ((L + 1) + L * (2 * N + 1)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (5 * N * L) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : L * (2 * N + 1) = 2 * N * L + L := by ring
          have h2 : 3 * L ≤ 3 * N * L := by nlinarith
          have h3 : 5 * N * L = 2 * N * L + 3 * N * L := by ring
          omega
  refine ⟨PitermanState (FDFAToNBAState F), inferInstance, D, ?_, hcard⟩
  rw [language_nbaToDPA B]
  exact characterizes_fdfaToNBA F hsat

end MainResults

end Papers.arxiv_1612_08154
