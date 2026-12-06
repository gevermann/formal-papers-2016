module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.BackwardCompleteness
public import Papers.arxiv_1608_05787.DiophantineHalting
public import Papers.arxiv_1608_05787.ExpPrograms
public import Papers.arxiv_1608_05787.GaussianElimination

import Mathlib.Tactic.Positivity

/-!
# Bidirectional Turing-Completeness of `ERC₀` (`Theorem 4.8`, `Corollary 4.10`, `Theorem 5.3`)

Unifies the forward computability theorem (`Theorem 4.8`, `Corollary 4.10`) from
`DenotationalSemantics.lean` and the backward realizability theorem (`Theorem 5.3`) from
`BackwardCompleteness.lean` into exact bidirectional equivalences characterizing `ERC₀`:

- **`erc0_real_turing_completeness`**: a partial real function `f : TupleVal tys → Flat ℝ` on
  mixed integer/real/real-array inputs is realizable by a well-typed `ERC₀` real program iff `f` is
  Type-2 computable (`IsComputablePartial`).
- **`erc0_int_turing_completeness`**: a partial integer multi-valued function
  `f : TupleVal tys → Set (Flat ℤ)` following the `X_{⊥}` convention
  (`∀ x, Flat.bot ∈ f x → f x = {Flat.bot}`) is realizable by a well-typed `ERC₀` integer program
  iff `f` is Type-2 computable (`IsComputableMulti`).
- Also proves the non-realizability witness `not_exists_erc0_intProg_zeroTest` (exact zero-test on
  `ℝ` is not realizable in `ERC₀`) and re-exports the Diophantine halting undecidability results
  of `Remark 1.1` (`DiophantineHalting.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-- **Bidirectional Turing-Completeness for `ERC₀` Real Programs** (`Corollary 4.10` +
`Theorem 5.3(1)`, `lmcs_final.tex` lines 1554 & 2257): for any duplicate-free input list
`inputs : List (Var × InputTy)` and fresh precision variable `precVar`, a partial real function
`f : TupleVal (inputs.map Prod.snd) → Flat ℝ` is realizable by an `ERC₀` real program iff `f` is
Type-2 computable. -/
theorem erc0_real_turing_completeness
    (precVar : Var) (inputs : List (Var × InputTy))
    (hnd : Ctx.NoDup ((precVar, Ty.int) :: inputCtx inputs))
    (f : TupleVal (inputs.map Prod.snd) → Flat ℝ) :
    (∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
        (hP : RealProgram.WellTyped ⟨precVar, inputs, body, ret⟩),
      RealProgram.Realizes ExtInterp.empty ⟨precVar, inputs, body, ret⟩ hP f) ↔
    IsComputablePartial (tupleRep (inputs.map Prod.snd)) realRep f := by
  constructor
  · rintro ⟨body, ret, hP, hreal⟩
    exact hreal.isComputable ExtInterp.empty_isComputable
  · exact exists_realProg_realizes_of_isComputablePartial precVar inputs hnd

/-- **Bidirectional Turing-Completeness for `ERC₀` Integer Multi-Valued Programs**
(`Corollary 4.10` + `Theorem 5.3(2)`, `lmcs_final.tex` lines 1554 & 2258): for any duplicate-free
input list `inputs : List (Var × InputTy)` and partial integer multi-valued function
`f : TupleVal (inputs.map Prod.snd) → Set (Flat ℤ)` following the `X_{⊥}` convention
(`∀ x, Flat.bot ∈ f x → f x = {Flat.bot}`), `f` is realizable by an `ERC₀` integer program iff `f`
is Type-2 computable. -/
theorem erc0_int_turing_completeness
    (inputs : List (Var × InputTy)) (hnd : (inputCtx inputs).NoDup)
    (f : TupleVal (inputs.map Prod.snd) → Set (Flat ℤ))
    (hbot : ∀ x, Flat.bot ∈ f x → f x = {Flat.bot}) :
    (∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
        (hP : IntProgram.WellTyped ⟨inputs, body, ret⟩),
      IntProgram.Realizes ExtInterp.empty ⟨inputs, body, ret⟩ hP f) ↔
    IsComputableMulti (tupleRep (inputs.map Prod.snd)) intRep f := by
  constructor
  · rintro ⟨body, ret, hP, hreal⟩
    exact hreal.isComputable ExtInterp.empty_isComputable
  · exact exists_intProg_realizes_of_isComputableMulti inputs hnd (f := f) hbot

/-- **Non-realizability witness**: the exact zero-test predicate `ℝ → Set (Flat ℤ)` sending `0` to
`{1}` and `x ≠ 0` to `{0}` is NOT realizable by any `ERC₀` integer program (combining
`Corollary 4.10` with continuity of Type-2 computable functions on `ℝ`). -/
theorem not_exists_erc0_intProg_zeroTest :
    ¬ ∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
        (hP : IntProgram.WellTyped ⟨[(0, .real)], body, ret⟩),
      IntProgram.Realizes ExtInterp.empty ⟨[(0, .real)], body, ret⟩ hP
        (fun (args : ℝ × Unit) ↦ if args.1 = 0 then {Flat.val 1} else {Flat.val 0}) := by
  rintro ⟨body, ret, hP, hreal⟩
  obtain ⟨F, hF, hrealF⟩ := hreal.isComputable ExtInterp.empty_isComputable
  obtain ⟨barTau, _, _, hbt_conv⟩ := exists_slice_of_isType2Computable hF
  let p0 : ℕ → ℕ := fun k ↦ if k.bodd then 0 else encodeInt 0
  have hp0 : (((0 : ℝ), ()) : TupleVal [.real]) ∈ tupleRep [.real] p0 := by
    rw [mem_tupleRep_iff_forall]
    intro k
    by_cases hb : k.bodd
    · simp [tupleCoordPred_nil, tupleCoordPred_cons, p0, hb]
    · simp only [tupleCoordPred_cons, inputCoordPred_real,
      p0, hb, Bool.false_eq_true, ↓reduceIte,
        decodeInt_encodeInt, Int.cast_zero, zero_mul, sub_zero, abs_zero]
      exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hnb0 : Flat.bot ∉ (if (0 : ℝ) = 0 then ({Flat.val 1} : Set (Flat ℤ)) else {Flat.val 0}) := by
    simp
  obtain ⟨q0, hq0F, z0, hz0_mem, hz0_rep⟩ := hrealF hp0 hnb0
  have hz0_eq : z0 = 1 := by
    simp only [↓reduceIte, Set.mem_singleton_iff, Flat.val.injEq] at hz0_mem; exact hz0_mem
  obtain ⟨N, hN⟩ := (hbt_conv hq0F).2 0
  rw [mem_intRep_iff.mp hz0_rep 0, hz0_eq] at hN
  let r : ℝ := (2 : ℝ) ^ (-(N : ℤ))
  have hr_pos : 0 < r := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let w : List ℕ := List.ofFn (fun i : Fin N ↦ p0 i.val)
  have hw_ok : ∀ k (hk : k < w.length),
      tupleCoordPred [.real] ((r, ()) : TupleVal [.real]) k w[k] := by
    intro k hk
    have hkN : k < N := by simpa [w] using hk
    have hwk : w[k] = p0 k := by simp [w]
    rw [hwk]
    by_cases hb : k.bodd
    · simp [tupleCoordPred_nil, tupleCoordPred_cons, p0, hb]
    · simp only [tupleCoordPred_cons, inputCoordPred_real,
      p0, hb, Bool.false_eq_true, ↓reduceIte,
        decodeInt_encodeInt, Int.cast_zero, zero_mul, sub_zero, abs_of_pos hr_pos]
      have hdiv : k.div2 ≤ k := by rw [Nat.div2_val]; omega
      change (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(k.div2 : ℤ))
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  obtain ⟨pr, hpr_mem, hpr_pref⟩ := exists_name_extending_prefix hw_ok
  have hpref_eq :
      Computability.prefixWord (intStream pr) N = Computability.prefixWord (intStream p0) N := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hiN : i < N := by simpa using hi
    have hiw : i < w.length := by simpa [w] using hiN
    have hpr_i : pr i = p0 i := by
      have h1 : (Computability.prefixWord pr w.length)[i]'(by simpa using hiw) = w[i] := by
        simp [hpr_pref]
      simpa [Computability.getElem_prefixWord, w] using h1
    simp [Computability.getElem_prefixWord, intStream_apply, hpr_i]
  have hnbr : Flat.bot ∉ (if r = 0 then ({Flat.val 1} : Set (Flat ℤ)) else {Flat.val 0}) := by
    simp [hr_ne]
  obtain ⟨qr, hqrF, zr, hzr_mem, hzr_rep⟩ := hrealF hpr_mem hnbr
  have hzr_eq : zr = 0 := by
    simp only [hr_ne, ↓reduceIte, Set.mem_singleton_iff, Flat.val.injEq] at hzr_mem; exact hzr_mem
  obtain ⟨M, hM⟩ := (hbt_conv hqrF).2 0
  rw [mem_intRep_iff.mp hzr_rep 0, hzr_eq] at hM
  rw [← hpref_eq] at hN
  rcases le_total N M with hNM | hMN
  · rcases (hbt_conv hqrF).1 N M hNM with ⟨t, ht⟩
    have hltN : 0 < (barTau (Computability.prefixWord (intStream pr) N)).length := by
      by_contra h0; rw [List.getElem?_eq_none (not_lt.mp h0)] at hN; cases hN
    have hget : (barTau (Computability.prefixWord (intStream pr) M))[0]? = some 1 := by
      rw [← ht, List.getElem?_append_left hltN, hN]
    have : (1 : ℤ) = 0 := Option.some.inj (hget.symm.trans hM)
    omega
  · rcases (hbt_conv hqrF).1 M N hMN with ⟨t, ht⟩
    have hltM : 0 < (barTau (Computability.prefixWord (intStream pr) M)).length := by
      by_contra h0; rw [List.getElem?_eq_none (not_lt.mp h0)] at hM; cases hM
    have hget : (barTau (Computability.prefixWord (intStream pr) N))[0]? = some 0 := by
      rw [← ht, List.getElem?_append_left hltM, hM]
    have : (0 : ℤ) = 1 := Option.some.inj (hget.symm.trans hN)
    omega

end Papers.arxiv_1608_05787
