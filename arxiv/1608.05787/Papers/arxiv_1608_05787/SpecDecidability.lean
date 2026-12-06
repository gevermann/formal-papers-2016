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


public import Papers.arxiv_1608_05787.Pow2SentenceBridge
public import Papers.arxiv_1608_05787.SpecCoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decidability of `T_0` via Compilation to `(ℝ, 2^ℤ)` (`Theorem 6.2(a)`)

Formalizes **Theorem 6.2(a)** (`t:Eike`, `lmcs_final.tex` lines 2466–2536):
compiles `SpecFormula ExtSig.empty` (`L_0`) primitive-recursively into `RealPow2Formula` and
transfers van den Dries's decidability theorem to `computablePred_specFormula0_sentence_truth`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 4. Primitive-Recursive Compilation `L_0 → RealPow2Formula` (`Theorem 6.2(a)`) -/

section CompileToRealPow2

/-- Encodes Kleene values into `{0, 1, 2} ⊆ ℝ` (`ff ↦ 0, uu ↦ 1, tt ↦ 2`). -/
def kleeneToReal : Kleene → ℝ
  | .ff => 0
  | .uu => 1
  | .tt => 2

theorem kleeneToReal_inj : Function.Injective kleeneToReal := by
  intro a b h; cases a <;> cases b <;> simp [kleeneToReal] at h ⊢

theorem kleeneToReal_kneg (b : Kleene) : kleeneToReal (Kleene.kneg b) = 2 - kleeneToReal b := by
  cases b <;> norm_num [kleeneToReal, Kleene.kneg_tt, Kleene.kneg_ff, Kleene.kneg_uu]

theorem kleeneToReal_kland (a b : Kleene) :
    kleeneToReal (Kleene.kland a b) = min (kleeneToReal a) (kleeneToReal b) := by
  cases a <;> cases b <;> norm_num [kleeneToReal, Kleene.kland_tt_left, Kleene.kland_ff_left,
    Kleene.kland_ff_right, Kleene.kland_uu_tt, Kleene.kland_uu_uu]

theorem kleeneToReal_klor (a b : Kleene) :
    kleeneToReal (Kleene.klor a b) = max (kleeneToReal a) (kleeneToReal b) := by
  cases a <;> cases b <;> norm_num [kleeneToReal, Kleene.klor_tt_left, Kleene.klor_ff_left,
    Kleene.klor_tt_right, Kleene.klor_uu_ff, Kleene.klor_uu_uu]

/-- Four-bucket agreement between a three-sorted `SpecEnv` and a single-sorted real valuation `v`:
`4k ↦ realVar k`, `4k+1 ↦ 2^(intVar k)`, `4k+2 ↦ kleeneToReal (kleeneVar k)` (slots `4k+3` are
auxiliary scratch registers). -/
def AgreesMod4 (ρ : SpecEnv) (v : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    v (4 * k) = ρ.realVar k ∧
    v (4 * k + 1) = iota (ρ.intVar k) ∧
    v (4 * k + 2) = kleeneToReal (ρ.kleeneVar k)

theorem agreesMod4_update_aux {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v)
    {a : ℕ} (ha : a % 4 = 3) (r : ℝ) : AgreesMod4 ρ (Function.update v a r) := by
  intro k
  have h0 : 4 * k ≠ a := by omega
  have h1 : 4 * k + 1 ≠ a := by omega
  have h2 : 4 * k + 2 ≠ a := by omega
  simp [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2, h k]

theorem agreesMod4_defaultPow2Valuation :
    AgreesMod4 zeroSpecEnv (defaultPow2Valuation true) := by
  intro k
  have hm0 : (4 * k) % 2 = 0 := by omega
  have hm1 : (4 * k + 1) % 2 = 1 := by omega
  have hm2 : (4 * k + 2) % 2 = 0 := by omega
  simp [zeroSpecEnv_intVar, zeroSpecEnv_realVar, zeroSpecEnv_kleeneVar, defaultPow2Valuation_apply,
    kleeneToReal, hm0, hm1, hm2, iota_zero]

theorem agreesMod4_setReal {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v) (k : ℕ) (r : ℝ) :
    AgreesMod4 (ρ.setReal k r) (Function.update v (4 * k) r) := by
  intro j
  have h1 : 4 * j + 1 ≠ 4 * k := by omega
  have h2 : 4 * j + 2 ≠ 4 * k := by omega
  by_cases hjk : j = k
  · subst hjk
    exact ⟨by simp, by rw [Function.update_of_ne h1]; exact (h j).2.1,
      by rw [Function.update_of_ne h2]; exact (h j).2.2⟩
  · have h0 : 4 * j ≠ 4 * k := by omega
    simp [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne hjk, h j]

theorem agreesMod4_setInt {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v) (k : ℕ) (z : ℤ) :
    AgreesMod4 (ρ.setInt k z) (Function.update v (4 * k + 1) (iota z)) := by
  intro j
  have h0 : 4 * j ≠ 4 * k + 1 := by omega
  have h2 : 4 * j + 2 ≠ 4 * k + 1 := by omega
  by_cases hjk : j = k
  · subst hjk
    exact ⟨by rw [Function.update_of_ne h0]; exact (h j).1, by simp,
      by rw [Function.update_of_ne h2]; exact (h j).2.2⟩
  · have h1 : 4 * j + 1 ≠ 4 * k + 1 := by omega
    simp [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne hjk, h j]

theorem agreesMod4_setKleene {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v) (k : ℕ) (b : Kleene) :
    AgreesMod4 (ρ.setKleene k b) (Function.update v (4 * k + 2) (kleeneToReal b)) := by
  intro j
  have h0 : 4 * j ≠ 4 * k + 2 := by omega
  have h1 : 4 * j + 1 ≠ 4 * k + 2 := by omega
  by_cases hjk : j = k
  · subst hjk
    exact ⟨by rw [Function.update_of_ne h0]; exact (h j).1,
      by rw [Function.update_of_ne h1]; exact (h j).2.1, by simp⟩
  · have h2 : 4 * j + 2 ≠ 4 * k + 2 := by omega
    simp [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne hjk, h j]

/-- Fixed auxiliary-register combinator binding register `7` to the unique value of `φ` (at `3`). -/
def bindAux1 (φ body : RealPow2Formula) : RealPow2Formula :=
  .existsReal 7 (.and (.existsReal 3 (.and (.eq (.var 3) (.var 7)) φ)) body)

/-- Fixed auxiliary-register combinator binding registers `7` and `11` to the unique values of
`φ₁` and `φ₂` (each evaluated at register `3`), leaving register `3` free in `body`. -/
def bindAux2 (φ₁ φ₂ body : RealPow2Formula) : RealPow2Formula :=
  .existsReal 7 (.and (.existsReal 3 (.and (.eq (.var 3) (.var 7)) φ₁))
    (.existsReal 11 (.and (.existsReal 3 (.and (.eq (.var 3) (.var 11)) φ₂)) body)))

theorem eval_bindAux1 {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v)
    {φ body : RealPow2Formula} {a : ℝ}
    (hφ : ∀ v', AgreesMod4 ρ v' → (φ.eval v' ↔ v' 3 = a)) :
    (bindAux1 φ body).eval v ↔ body.eval (Function.update v 7 a) := by
  simp only [bindAux1]
  constructor
  · rintro ⟨r₁, ⟨r₀, hr₀, hφ'⟩, hb⟩
    have hag := agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) r₁)
      (by decide : 3 % 4 = 3) r₀
    rw [hφ _ hag] at hφ'
    simp only [Function.update_self] at hr₀ hφ'
    have heq : r₁ = a := hr₀.symm.trans hφ'
    rwa [← heq]
  · intro hb
    refine ⟨a, ⟨a, by simp, ?_⟩, hb⟩
    have hag := agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) a)
      (by decide : 3 % 4 = 3) a
    rw [hφ _ hag]; simp

theorem eval_bindAux2 {ρ : SpecEnv} {v : ℕ → ℝ} (h : AgreesMod4 ρ v)
    {φ₁ φ₂ body : RealPow2Formula} {a₁ a₂ : ℝ}
    (hφ₁ : ∀ v', AgreesMod4 ρ v' → (φ₁.eval v' ↔ v' 3 = a₁))
    (hφ₂ : ∀ v', AgreesMod4 ρ v' → (φ₂.eval v' ↔ v' 3 = a₂)) :
    (bindAux2 φ₁ φ₂ body).eval v ↔
      body.eval (Function.update (Function.update v 7 a₁) 11 a₂) := by
  simp only [bindAux2]
  constructor
  · rintro ⟨r₁, ⟨r₀, hr₀, hφ₁'⟩, r₂, ⟨r₀', hr₀', hφ₂'⟩, hb⟩
    have hag1 := agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) r₁)
      (by decide : 3 % 4 = 3) r₀
    rw [hφ₁ _ hag1] at hφ₁'
    simp only [Function.update_self] at hr₀ hφ₁'
    have heq1 : r₁ = a₁ := hr₀.symm.trans hφ₁'
    have hag2 := agreesMod4_update_aux
      (agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) r₁)
        (by decide : 11 % 4 = 3) r₂) (by decide : 3 % 4 = 3) r₀'
    rw [hφ₂ _ hag2] at hφ₂'
    simp only [Function.update_self] at hr₀' hφ₂'
    have heq2 : r₂ = a₂ := hr₀'.symm.trans hφ₂'
    rwa [← heq1, ← heq2]
  · intro hb
    refine ⟨a₁, ⟨a₁, by simp, ?_⟩, a₂, ⟨a₂, by simp, ?_⟩, hb⟩
    · rw [hφ₁ _ (agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) a₁)
        (by decide : 3 % 4 = 3) a₁)]; simp
    · rw [hφ₂ _ (agreesMod4_update_aux
        (agreesMod4_update_aux (agreesMod4_update_aux h (by decide : 7 % 4 = 3) a₁)
          (by decide : 11 % 4 = 3) a₂) (by decide : 3 % 4 = 3) a₂)]; simp

/-- Formula asserting `w = 2 ^ (Int.log 2 |x|)` in `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)`. -/
def log2GraphPow2 (x w : RealPow2Term) : RealPow2Formula :=
  let two : RealPow2Term := .add .one .one
  .and (.isPow2 w)
    (.or (.and (.eq x .zero) (.eq w .one))
      (.or (.and (.lt .zero x) (.and (.le w x) (.lt x (.mul two w))))
           (.and (.lt x .zero) (.and (.le w (.neg x)) (.lt (.neg x) (.mul two w))))))

theorem eval_log2GraphPow2 (v : ℕ → ℝ) (x w : RealPow2Term) :
    (log2GraphPow2 x w).eval v ↔ w.eval v = iota (Int.log 2 |x.eval v|) := by
  simp only [log2GraphPow2, RealPow2Formula.eval_and, RealPow2Formula.eval_isPow2,
    RealPow2Formula.eval_or, RealPow2Formula.eval_eq, RealPow2Formula.eval_lt,
    RealPow2Formula.eval_le, RealPow2Term.eval_zero, RealPow2Term.eval_one,
    RealPow2Term.eval_add, RealPow2Term.eval_mul, RealPow2Term.eval_neg]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  simp only [h11]
  rcases lt_trichotomy (x.eval v) 0 with hneg | hzero | hpos
  · have hne : x.eval v ≠ 0 := ne_of_lt hneg
    have hnot : ¬ (0 < x.eval v) := not_lt_of_gt hneg
    have habs : |x.eval v| = -x.eval v := abs_of_neg hneg
    have habs_pos : 0 < |x.eval v| := abs_pos.mpr hne
    simp only [hne, false_and, hnot, hneg, true_and, false_or, ← habs]
    constructor
    · rintro ⟨⟨z, hz⟩, hle, hlt⟩
      rw [← hz] at hle hlt ⊢
      congr 1
      have h1 : (2 : ℝ) ^ z ≤ |x.eval v| := by simpa [iota_def] using hle
      have h2 : |x.eval v| < (2 : ℝ) ^ (z + 1) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]; simpa [iota_def] using hlt
      have hl1 : (2 : ℝ) ^ Int.log 2 |x.eval v| ≤ |x.eval v| := by
        simpa using Int.zpow_log_le_self (b := 2) (by decide) habs_pos
      have hl2 : |x.eval v| < (2 : ℝ) ^ (Int.log 2 |x.eval v| + 1) := by
        simpa using Int.lt_zpow_succ_log_self (b := 2) (by decide) |x.eval v|
      have hlt1 : z < Int.log 2 |x.eval v| + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt h1 hl2)
      have hlt2 : Int.log 2 |x.eval v| < z + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hl1 h2)
      omega
    · intro heq
      rw [heq]
      refine ⟨⟨Int.log 2 |x.eval v|, rfl⟩, ?_, ?_⟩
      · simpa [iota_def] using Int.zpow_log_le_self (b := 2) (by decide) habs_pos
      · have h := Int.lt_zpow_succ_log_self (b := 2) (by decide) |x.eval v|
        rw [Nat.cast_ofNat, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at h
        simpa [iota_def] using h
  · simp only [hzero, abs_zero, Int.log_zero_right, iota_zero, true_and, lt_irrefl, false_and,
      or_false]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, by simp [h, iota_zero]⟩, h⟩⟩
  · have hne : x.eval v ≠ 0 := ne_of_gt hpos
    have hnot : ¬ (x.eval v < 0) := not_lt_of_gt hpos
    have habs : |x.eval v| = x.eval v := abs_of_pos hpos
    simp only [hne, false_and, hnot, hpos, true_and, false_or, or_false, habs]
    constructor
    · rintro ⟨⟨z, hz⟩, hle, hlt⟩
      rw [← hz] at hle hlt ⊢
      congr 1
      have h1 : (2 : ℝ) ^ z ≤ x.eval v := by simpa [iota_def] using hle
      have h2 : x.eval v < (2 : ℝ) ^ (z + 1) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]; simpa [iota_def] using hlt
      have hl1 : (2 : ℝ) ^ Int.log 2 (x.eval v) ≤ x.eval v := by
        simpa using Int.zpow_log_le_self (b := 2) (by decide) hpos
      have hl2 : x.eval v < (2 : ℝ) ^ (Int.log 2 (x.eval v) + 1) := by
        simpa using Int.lt_zpow_succ_log_self (b := 2) (by decide) (x.eval v)
      have hlt1 : z < Int.log 2 (x.eval v) + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt h1 hl2)
      have hlt2 : Int.log 2 (x.eval v) < z + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hl1 h2)
      omega
    · intro heq
      rw [heq]
      refine ⟨⟨Int.log 2 (x.eval v), rfl⟩, ?_, ?_⟩
      · simpa [iota_def] using Int.zpow_log_le_self (b := 2) (by decide) hpos
      · have h := Int.lt_zpow_succ_log_self (b := 2) (by decide) (x.eval v)
        rw [Nat.cast_ofNat, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at h
        simpa [iota_def] using h

/-- Compiles `SpecKleeneTerm` to a `RealPow2Formula` characterizing `v 3 = kleeneToReal (t.eval
ρ)`. -/
def compileKleeneTerm : SpecKleeneTerm → RealPow2Formula
  | .var k => .eq (.var 3) (.var (4 * k + 2))
  | .ff => .eq (.var 3) .zero
  | .uu => .eq (.var 3) .one
  | .tt => .eq (.var 3) (.add .one .one)
  | .kneg t => bindAux1 (compileKleeneTerm t) (.eq (.var 3) (.sub (.add .one .one) (.var 7)))
  | .kland t₁ t₂ =>
      bindAux2 (compileKleeneTerm t₁) (compileKleeneTerm t₂)
        (.or (.and (.le (.var 7) (.var 11)) (.eq (.var 3) (.var 7)))
             (.and (.lt (.var 11) (.var 7)) (.eq (.var 3) (.var 11))))
  | .klor t₁ t₂ =>
      bindAux2 (compileKleeneTerm t₁) (compileKleeneTerm t₂)
        (.or (.and (.le (.var 7) (.var 11)) (.eq (.var 3) (.var 11)))
             (.and (.lt (.var 11) (.var 7)) (.eq (.var 3) (.var 7))))

mutual
/-- Compiles `SpecIntTerm` to a `RealPow2Formula` characterizing `v 3 = iota (t.eval ρ)`. -/
def compileIntTerm : SpecIntTerm → RealPow2Formula
  | .var k => .eq (.var 3) (.var (4 * k + 1))
  | .zero => .eq (.var 3) .one
  | .one => .eq (.var 3) (.add .one .one)
  | .add t₁ t₂ =>
    bindAux2 (compileIntTerm t₁) (compileIntTerm t₂) (.eq (.var 3) (.mul (.var 7) (.var 11)))
  | .sub t₁ t₂ =>
    bindAux2 (compileIntTerm t₁) (compileIntTerm t₂) (.eq (.mul (.var 3) (.var 11)) (.var 7))
  | .neg t => bindAux1 (compileIntTerm t) (.eq (.mul (.var 3) (.var 7)) .one)
  | .floorLog2Abs r => bindAux1 (compileRealTerm r) (log2GraphPow2 (.var 7) (.var 3))

/-- Compiles `SpecRealTerm` to a `RealPow2Formula` characterizing `v 3 = r.eval ρ`. -/
def compileRealTerm : SpecRealTerm → RealPow2Formula
  | .var k => .eq (.var 3) (.var (4 * k))
  | .zero => .eq (.var 3) .zero
  | .one => .eq (.var 3) .one
  | .add r₁ r₂ =>
    bindAux2 (compileRealTerm r₁) (compileRealTerm r₂) (.eq (.var 3) (.add (.var 7) (.var 11)))
  | .sub r₁ r₂ =>
    bindAux2 (compileRealTerm r₁) (compileRealTerm r₂) (.eq (.var 3) (.sub (.var 7) (.var 11)))
  | .mul r₁ r₂ =>
    bindAux2 (compileRealTerm r₁) (compileRealTerm r₂) (.eq (.var 3) (.mul (.var 7) (.var 11)))
  | .neg r => bindAux1 (compileRealTerm r) (.eq (.var 3) (.neg (.var 7)))
  | .iota t => compileIntTerm t
end

/-- Compiles any `L_0` formula `SpecFormula ExtSig.empty` into `RealPow2Formula`
(`Theorem 6.2(a)`, `lmcs_final.tex` lines 2507–2536). -/
def compileSpec0 : SpecFormula ExtSig.empty → RealPow2Formula
  | .kleeneEq t₁ t₂ =>
    bindAux2 (compileKleeneTerm t₁) (compileKleeneTerm t₂) (.eq (.var 7) (.var 11))
  | .intEq t₁ t₂ => bindAux2 (compileIntTerm t₁) (compileIntTerm t₂) (.eq (.var 7) (.var 11))
  | .intLe t₁ t₂ => bindAux2 (compileIntTerm t₁) (compileIntTerm t₂) (.le (.var 7) (.var 11))
  | .divMult k t =>
      bindAux1 (compileIntTerm t)
        (.existsReal 11 (.and (.isPow2 (.var 11)) (.eq ((RealPow2Term.var 11).powNat k) (.var 7))))
  | .realEq r₁ r₂ => bindAux2 (compileRealTerm r₁) (compileRealTerm r₂) (.eq (.var 7) (.var 11))
  | .realLt r₁ r₂ => bindAux2 (compileRealTerm r₁) (compileRealTerm r₂) (.lt (.var 7) (.var 11))
  | .not φ => .not (compileSpec0 φ)
  | .and φ ψ => .and (compileSpec0 φ) (compileSpec0 ψ)
  | .existsKleene k φ =>
      let vk : RealPow2Term := .var (4 * k + 2)
      .existsReal (4 * k + 2)
        (.and (.or (.eq vk .zero) (.or (.eq vk .one) (.eq vk (.add .one .one)))) (compileSpec0 φ))
  | .existsInt k φ => .existsReal (4 * k + 1) (.and (.isPow2 (.var (4 * k + 1))) (compileSpec0 φ))
  | .existsReal k φ => .existsReal (4 * k) (compileSpec0 φ)
  | .graphF f _ _ => Fin.elim0 f
  | .graphG g _ _ => Fin.elim0 g

private lemma eval_compileKleeneTerm (t : SpecKleeneTerm) {ρ : SpecEnv} {v : ℕ → ℝ}
    (h : AgreesMod4 ρ v) : (compileKleeneTerm t).eval v ↔ v 3 = kleeneToReal (t.eval ρ) := by
  induction t generalizing v with
  | var k => simp [compileKleeneTerm, (h k).2.2]
  | ff => simp [compileKleeneTerm, kleeneToReal]
  | uu => simp [compileKleeneTerm, kleeneToReal]
  | tt => simp [compileKleeneTerm, kleeneToReal]; norm_num
  | kneg t ih =>
    rw [compileKleeneTerm, eval_bindAux1 h (fun _ hv ↦ ih hv)]
    simp [kleeneToReal_kneg]
    norm_num
  | kland t₁ t₂ ih₁ ih₂ =>
    rw [compileKleeneTerm, eval_bindAux2 h (fun _ hv ↦ ih₁ hv) (fun _ hv ↦ ih₂ hv)]
    simp only [RealPow2Formula.eval_or, RealPow2Formula.eval_and, RealPow2Formula.eval_le,
      RealPow2Formula.eval_lt, RealPow2Formula.eval_eq, RealPow2Term.eval_var,
      SpecKleeneTerm.eval_kland, Function.update_self,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), kleeneToReal_kland]
    rcases le_or_gt (kleeneToReal (t₁.eval ρ)) (kleeneToReal (t₂.eval ρ)) with hle | hgt
    · have hnot : ¬ kleeneToReal (t₂.eval ρ) < kleeneToReal (t₁.eval ρ) := not_lt.mpr hle
      simp [hle, hnot]
    · have hnot : ¬ kleeneToReal (t₁.eval ρ) ≤ kleeneToReal (t₂.eval ρ) := not_le.mpr hgt
      simp [hgt, hnot, min_eq_right hgt.le]
  | klor t₁ t₂ ih₁ ih₂ =>
    rw [compileKleeneTerm, eval_bindAux2 h (fun _ hv ↦ ih₁ hv) (fun _ hv ↦ ih₂ hv)]
    simp only [RealPow2Formula.eval_or, RealPow2Formula.eval_and, RealPow2Formula.eval_le,
      RealPow2Formula.eval_lt, RealPow2Formula.eval_eq, RealPow2Term.eval_var,
      SpecKleeneTerm.eval_klor, Function.update_self,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), kleeneToReal_klor]
    rcases le_or_gt (kleeneToReal (t₁.eval ρ)) (kleeneToReal (t₂.eval ρ)) with hle | hgt
    · have hnot : ¬ kleeneToReal (t₂.eval ρ) < kleeneToReal (t₁.eval ρ) := not_lt.mpr hle
      simp [hle, hnot]
    · have hnot : ¬ kleeneToReal (t₁.eval ρ) ≤ kleeneToReal (t₂.eval ρ) := not_le.mpr hgt
      simp [hgt, hnot, max_eq_left hgt.le]

mutual
private lemma eval_compileIntTerm {ρ : SpecEnv} :
    ∀ (t : SpecIntTerm) {v : ℕ → ℝ}, AgreesMod4 ρ v →
      ((compileIntTerm t).eval v ↔ v 3 = iota (t.eval ρ))
  | .var k, _, h => by simp [compileIntTerm, (h k).2.1]
  | .zero, _, _ => by simp [compileIntTerm, iota_zero]
  | .one, _, _ => by simp [compileIntTerm, iota_def]; norm_num
  | .add t₁ t₂, _, h => by
    rw [compileIntTerm,
      eval_bindAux2 h (fun _ hv ↦ eval_compileIntTerm t₁ hv) (fun _ hv ↦ eval_compileIntTerm t₂ hv)]
    simp [iota_add]
  | .sub t₁ t₂, _, h => by
    rw [compileIntTerm,
      eval_bindAux2 h (fun _ hv ↦ eval_compileIntTerm t₁ hv) (fun _ hv ↦ eval_compileIntTerm t₂ hv)]
    simp only [RealPow2Formula.eval_eq, RealPow2Term.eval_mul, RealPow2Term.eval_var,
      SpecIntTerm.eval_sub, Function.update_self,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7)]
    have hsub : iota (t₁.eval ρ - t₂.eval ρ) = iota (t₁.eval ρ) / iota (t₂.eval ρ) := by
      simp only [iota_def, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hne : iota (t₂.eval ρ) ≠ 0 := iota_ne_zero _
    rw [hsub]
    exact ⟨fun hm ↦ by rw [← hm, mul_div_cancel_right₀ _ hne],
      fun heq ↦ by rw [heq, div_mul_cancel₀ _ hne]⟩
  | .neg t, _, h => by
    rw [compileIntTerm, eval_bindAux1 h (fun _ hv ↦ eval_compileIntTerm t hv)]
    simp only [RealPow2Formula.eval_eq, RealPow2Term.eval_mul, RealPow2Term.eval_var,
      RealPow2Term.eval_one, SpecIntTerm.eval_neg, Function.update_self,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), iota_neg]
    have hne : iota (t.eval ρ) ≠ 0 := iota_ne_zero _
    exact ⟨fun hm ↦ eq_inv_of_mul_eq_one_left hm, fun heq ↦ by rw [heq, inv_mul_cancel₀ hne]⟩
  | .floorLog2Abs r, _, h => by
    rw [compileIntTerm, eval_bindAux1 h (fun _ hv ↦ eval_compileRealTerm r hv), eval_log2GraphPow2]
    simp

private lemma eval_compileRealTerm {ρ : SpecEnv} :
    ∀ (r : SpecRealTerm) {v : ℕ → ℝ}, AgreesMod4 ρ v →
      ((compileRealTerm r).eval v ↔ v 3 = r.eval ρ)
  | .var k, _, h => by simp [compileRealTerm, (h k).1]
  | .zero, _, _ => by simp [compileRealTerm]
  | .one, _, _ => by simp [compileRealTerm]
  | .add r₁ r₂, _, h => by
    rw [compileRealTerm,
      eval_bindAux2 h (fun _ hv ↦ eval_compileRealTerm r₁ hv)
        (fun _ hv ↦ eval_compileRealTerm r₂ hv)]
    simp
  | .sub r₁ r₂, _, h => by
    rw [compileRealTerm,
      eval_bindAux2 h (fun _ hv ↦ eval_compileRealTerm r₁ hv)
        (fun _ hv ↦ eval_compileRealTerm r₂ hv)]
    simp
  | .mul r₁ r₂, _, h => by
    rw [compileRealTerm,
      eval_bindAux2 h (fun _ hv ↦ eval_compileRealTerm r₁ hv)
        (fun _ hv ↦ eval_compileRealTerm r₂ hv)]
    simp
  | .neg r, _, h => by
    rw [compileRealTerm, eval_bindAux1 h (fun _ hv ↦ eval_compileRealTerm r hv)]
    simp
  | .iota t, _, h => eval_compileIntTerm t h
end

private lemma eval_compileIntReal_mutual {ρ : SpecEnv} :
    (∀ t : SpecIntTerm, ∀ {v : ℕ → ℝ}, AgreesMod4 ρ v →
      ((compileIntTerm t).eval v ↔ v 3 = iota (t.eval ρ))) ∧
    (∀ r : SpecRealTerm, ∀ {v : ℕ → ℝ}, AgreesMod4 ρ v →
      ((compileRealTerm r).eval v ↔ v 3 = r.eval ρ)) :=
  ⟨fun t _ h ↦ eval_compileIntTerm t h, fun r _ h ↦ eval_compileRealTerm r h⟩

/-- Exact semantic equivalence of `compileSpec0 : SpecFormula ExtSig.empty → RealPow2Formula`
(`Theorem 6.2(a)`, `lmcs_final.tex` lines 2507–2536). -/
theorem eval_compileSpec0 (φ : SpecFormula ExtSig.empty) {ρ : SpecEnv} {v : ℕ → ℝ}
    (h : AgreesMod4 ρ v) :
    (compileSpec0 φ).eval v ↔ φ.eval ExtInterp.empty ρ := by
  induction φ generalizing ρ v with
  | kleeneEq t₁ t₂ =>
    rw [compileSpec0, eval_bindAux2 h (fun _ hv ↦ eval_compileKleeneTerm t₁ hv)
      (fun _ hv ↦ eval_compileKleeneTerm t₂ hv)]
    simp [kleeneToReal_inj.eq_iff]
  | intEq t₁ t₂ =>
    rw [compileSpec0, eval_bindAux2 h (fun _ hv ↦ eval_compileIntReal_mutual.1 t₁ hv)
      (fun _ hv ↦ eval_compileIntReal_mutual.1 t₂ hv)]
    simp [iota_strictMono.injective.eq_iff]
  | intLe t₁ t₂ =>
    rw [compileSpec0, eval_bindAux2 h (fun _ hv ↦ eval_compileIntReal_mutual.1 t₁ hv)
      (fun _ hv ↦ eval_compileIntReal_mutual.1 t₂ hv)]
    simp [iota_strictMono.le_iff_le]
  | divMult k t =>
    rw [compileSpec0, eval_bindAux1 h (fun _ hv ↦ eval_compileIntReal_mutual.1 t hv)]
    simp only [RealPow2Formula.eval_existsReal, RealPow2Formula.eval_and,
      RealPow2Formula.eval_isPow2, RealPow2Formula.eval_eq, RealPow2Term.eval_powNat,
      RealPow2Term.eval_var, SpecFormula.eval_divMult, Function.update_self,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11)]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hpow⟩
      have hpow' : iota ((k : ℤ) * m) = iota (t.eval ρ) := by
        rw [← hpow, iota_def, iota_def, ← zpow_natCast, ← zpow_mul, mul_comm]
      exact ⟨m, (iota_strictMono.injective hpow').symm⟩
    · rintro ⟨m, hm⟩
      refine ⟨iota m, ⟨m, rfl⟩, ?_⟩
      rw [hm, iota_def, iota_def, ← zpow_natCast, ← zpow_mul, mul_comm]
  | realEq r₁ r₂ =>
    rw [compileSpec0, eval_bindAux2 h (fun _ hv ↦ eval_compileIntReal_mutual.2 r₁ hv)
      (fun _ hv ↦ eval_compileIntReal_mutual.2 r₂ hv)]
    simp
  | realLt r₁ r₂ =>
    rw [compileSpec0, eval_bindAux2 h (fun _ hv ↦ eval_compileIntReal_mutual.2 r₁ hv)
      (fun _ hv ↦ eval_compileIntReal_mutual.2 r₂ hv)]
    simp
  | not _ ih => simp [compileSpec0, ih h]
  | and _ _ ih₁ ih₂ => simp [compileSpec0, ih₁ h, ih₂ h]
  | existsKleene k _ ih =>
    simp only [compileSpec0, RealPow2Formula.eval_existsReal, RealPow2Formula.eval_and,
      RealPow2Formula.eval_or, RealPow2Formula.eval_eq, RealPow2Term.eval_var,
      RealPow2Term.eval_zero, RealPow2Term.eval_one, RealPow2Term.eval_add,
      SpecFormula.eval_existsKleene, Function.update_self]
    constructor
    · rintro ⟨r, hr, hφ⟩
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨.ff, (ih (agreesMod4_setKleene h k .ff)).mp hφ⟩
      · exact ⟨.uu, (ih (agreesMod4_setKleene h k .uu)).mp hφ⟩
      · exact ⟨.tt, (ih (agreesMod4_setKleene h k .tt)).mp hφ⟩
    · rintro ⟨b, hφ⟩
      refine ⟨kleeneToReal b, ?_, (ih (agreesMod4_setKleene h k b)).mpr hφ⟩
      cases b <;> simp [kleeneToReal]; norm_num
  | existsInt k _ ih =>
    simp only [compileSpec0, RealPow2Formula.eval_existsReal, RealPow2Formula.eval_and,
      RealPow2Formula.eval_isPow2, RealPow2Term.eval_var, SpecFormula.eval_existsInt,
      Function.update_self]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hφ⟩
      exact ⟨z, (ih (agreesMod4_setInt h k z)).mp hφ⟩
    · rintro ⟨z, hφ⟩
      exact ⟨iota z, ⟨z, rfl⟩, (ih (agreesMod4_setInt h k z)).mpr hφ⟩
  | existsReal k _ ih =>
    simp only [compileSpec0, RealPow2Formula.eval_existsReal, SpecFormula.eval_existsReal]
    exact exists_congr fun r ↦ ih (agreesMod4_setReal h k r)
  | graphF f _ _ => exact Fin.elim0 f
  | graphG g _ _ => exact Fin.elim0 g

private lemma primrec₂_bindAux1 : Primrec₂ bindAux1 :=
  RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 7)
    (RealPow2Formula.primrec₂_and.comp
      (RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 3)
        (RealPow2Formula.primrec₂_and.comp
          (Primrec.const (RealPow2Formula.eq (.var 3) (.var 7))) Primrec.fst))
      Primrec.snd)

private lemma primrec_bindAux2 {α : Type*} [Primcodable α]
    {f₁ f₂ fbody : α → RealPow2Formula} (h₁ : Primrec f₁) (h₂ : Primrec f₂) (hb : Primrec fbody) :
    Primrec fun a ↦ bindAux2 (f₁ a) (f₂ a) (fbody a) :=
  RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 7)
    (RealPow2Formula.primrec₂_and.comp
      (RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 3)
        (RealPow2Formula.primrec₂_and.comp
          (Primrec.const (RealPow2Formula.eq (.var 3) (.var 7))) h₁))
      (RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 11)
        (RealPow2Formula.primrec₂_and.comp
          (RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 3)
            (RealPow2Formula.primrec₂_and.comp
              (Primrec.const (RealPow2Formula.eq (.var 3) (.var 11))) h₂))
          hb)))

private lemma primrec_compileKleeneTerm : Primrec compileKleeneTerm := by
  have hv : Primrec fun k : ℕ ↦ RealPow2Formula.eq (.var 3) (.var (4 * k + 2)) :=
    RealPow2Formula.primrec₂_eq.comp (Primrec.const (RealPow2Term.var 3))
      (RealPow2Term.primrec_var.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
          (Primrec.const 2)))
  have hneg : Primrec fun r : RealPow2Formula ↦
      bindAux1 r (.eq (.var 3) (.sub (.add .one .one) (.var 7))) :=
    primrec₂_bindAux1.comp Primrec.id (Primrec.const _)
  have hand : Primrec fun p : RealPow2Formula × RealPow2Formula ↦
      bindAux2 p.1 p.2
        (.or (.and (.le (.var 7) (.var 11)) (.eq (.var 3) (.var 7)))
             (.and (.lt (.var 11) (.var 7)) (.eq (.var 3) (.var 11)))) :=
    primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _)
  have hor : Primrec fun p : RealPow2Formula × RealPow2Formula ↦
      bindAux2 p.1 p.2
        (.or (.and (.le (.var 7) (.var 11)) (.eq (.var 3) (.var 11)))
             (.and (.lt (.var 11) (.var 7)) (.eq (.var 3) (.var 7)))) :=
    primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _)
  refine (SpecKleeneTerm.primrec_fold hv (.eq (.var 3) .zero) (.eq (.var 3) .one)
    (.eq (.var 3) (.add .one .one)) hneg hand hor).of_eq fun t ↦ ?_
  induction t <;> simp_all [compileKleeneTerm]

private lemma primrec_compileIntReal : Primrec compileIntTerm ∧ Primrec compileRealTerm := by
  have hiV : Primrec fun k : ℕ ↦ RealPow2Formula.eq (.var 3) (.var (4 * k + 1)) :=
    RealPow2Formula.primrec₂_eq.comp (Primrec.const (RealPow2Term.var 3))
      (RealPow2Term.primrec_var.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)))
  have hrV : Primrec fun k : ℕ ↦ RealPow2Formula.eq (.var 3) (.var (4 * k)) :=
    RealPow2Formula.primrec₂_eq.comp (Primrec.const (RealPow2Term.var 3))
      (RealPow2Term.primrec_var.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id))
  exact specIntReal_primrec_mutual compileIntTerm compileRealTerm
    hiV (.eq (.var 3) .one) (.eq (.var 3) (.add .one .one))
    (primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _))
    (primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _))
    (primrec₂_bindAux1.comp Primrec.id (Primrec.const _))
    (primrec₂_bindAux1.comp Primrec.id (Primrec.const _))
    hrV (.eq (.var 3) .zero) (.eq (.var 3) .one)
    (primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _))
    (primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _))
    (primrec_bindAux2 Primrec.fst Primrec.snd (Primrec.const _))
    (primrec₂_bindAux1.comp Primrec.id (Primrec.const _))
    Primrec.id
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦
      rfl)

theorem primrec_compileSpec0 : Primrec compileSpec0 := by
  have hkEq : Primrec fun p : SpecKleeneTerm × SpecKleeneTerm ↦
      bindAux2 (compileKleeneTerm p.1) (compileKleeneTerm p.2) (.eq (.var 7) (.var 11)) :=
    primrec_bindAux2 (primrec_compileKleeneTerm.comp Primrec.fst)
      (primrec_compileKleeneTerm.comp Primrec.snd) (Primrec.const _)
  have hiEq : Primrec fun p : SpecIntTerm × SpecIntTerm ↦
      bindAux2 (compileIntTerm p.1) (compileIntTerm p.2) (.eq (.var 7) (.var 11)) :=
    primrec_bindAux2 (primrec_compileIntReal.1.comp Primrec.fst)
      (primrec_compileIntReal.1.comp Primrec.snd) (Primrec.const _)
  have hiLe : Primrec fun p : SpecIntTerm × SpecIntTerm ↦
      bindAux2 (compileIntTerm p.1) (compileIntTerm p.2) (.le (.var 7) (.var 11)) :=
    primrec_bindAux2 (primrec_compileIntReal.1.comp Primrec.fst)
      (primrec_compileIntReal.1.comp Primrec.snd) (Primrec.const _)
  have hdiv : Primrec fun p : ℕ × SpecIntTerm ↦
      bindAux1 (compileIntTerm p.2)
        (.existsReal 11 (.and (.isPow2 (.var 11))
          (.eq ((RealPow2Term.var 11).powNat p.1) (.var 7)))) :=
    primrec₂_bindAux1.comp (primrec_compileIntReal.1.comp Primrec.snd)
      (RealPow2Formula.primrec₂_existsReal.comp (Primrec.const 11)
        (RealPow2Formula.primrec₂_and.comp
          (Primrec.const (RealPow2Formula.isPow2 (RealPow2Term.var 11)))
          (RealPow2Formula.primrec₂_eq.comp
            (RealPow2Term.primrec₂_powNat.comp (Primrec.const (RealPow2Term.var 11)) Primrec.fst)
            (Primrec.const (RealPow2Term.var 7)))))
  have hrEq : Primrec fun p : SpecRealTerm × SpecRealTerm ↦
      bindAux2 (compileRealTerm p.1) (compileRealTerm p.2) (.eq (.var 7) (.var 11)) :=
    primrec_bindAux2 (primrec_compileIntReal.2.comp Primrec.fst)
      (primrec_compileIntReal.2.comp Primrec.snd) (Primrec.const _)
  have hrLt : Primrec fun p : SpecRealTerm × SpecRealTerm ↦
      bindAux2 (compileRealTerm p.1) (compileRealTerm p.2) (.lt (.var 7) (.var 11)) :=
    primrec_bindAux2 (primrec_compileIntReal.2.comp Primrec.fst)
      (primrec_compileIntReal.2.comp Primrec.snd) (Primrec.const _)
  have hexK : Primrec fun p : ℕ × RealPow2Formula ↦
      let vk : RealPow2Term := .var (4 * p.1 + 2)
      RealPow2Formula.existsReal (4 * p.1 + 2)
        (.and (.or (.eq vk .zero) (.or (.eq vk .one) (.eq vk (.add .one .one)))) p.2) := by
    have hv : Primrec fun p : ℕ × RealPow2Formula ↦ 4 * p.1 + 2 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) (Primrec.const 2)
    have hvt : Primrec fun p : ℕ × RealPow2Formula ↦ RealPow2Term.var (4 * p.1 + 2) :=
      RealPow2Term.primrec_var.comp hv
    exact RealPow2Formula.primrec₂_existsReal.comp hv
      (RealPow2Formula.primrec₂_and.comp
        (RealPow2Formula.primrec₂_or.comp
          (RealPow2Formula.primrec₂_eq.comp hvt (Primrec.const RealPow2Term.zero))
          (RealPow2Formula.primrec₂_or.comp
            (RealPow2Formula.primrec₂_eq.comp hvt (Primrec.const RealPow2Term.one))
            (RealPow2Formula.primrec₂_eq.comp hvt
              (Primrec.const (RealPow2Term.add .one .one)))))
        Primrec.snd)
  have hexI : Primrec fun p : ℕ × RealPow2Formula ↦
      RealPow2Formula.existsReal (4 * p.1 + 1)
        (.and (.isPow2 (.var (4 * p.1 + 1))) p.2) := by
    have hv : Primrec fun p : ℕ × RealPow2Formula ↦ 4 * p.1 + 1 :=
      Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst)
    exact RealPow2Formula.primrec₂_existsReal.comp hv
      (RealPow2Formula.primrec₂_and.comp
        (RealPow2Formula.primrec_isPow2.comp (RealPow2Term.primrec_var.comp hv)) Primrec.snd)
  have hexR : Primrec fun p : ℕ × RealPow2Formula ↦
      RealPow2Formula.existsReal (4 * p.1) p.2 :=
    RealPow2Formula.primrec₂_existsReal.comp
      (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) Primrec.snd
  exact SpecFormula0.primrec_fold compileSpec0 hkEq hiEq hiLe hdiv hrEq hrLt
    RealPow2Formula.primrec_not
    (RealPow2Formula.primrec₂_and.comp Primrec.fst Primrec.snd)
    hexK hexI hexR
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Theorem 6.2(a) — Evaluation at `zeroSpecEnv`** (`t:Eike`): truth of any formula in the
full three-sorted specification language `L_0` at `zeroSpecEnv` is computable (`ComputablePred`). -/
theorem computablePred_specFormula0_eval_zeroEnv :
    ComputablePred fun φ : SpecFormula ExtSig.empty ↦ φ.eval ExtInterp.empty zeroSpecEnv := by
  have hdef := computablePred_realPow2_eval_default true
  have hpull : ComputablePred fun φ : SpecFormula ExtSig.empty ↦
      (compileSpec0 φ).eval (defaultPow2Valuation true) := by
    classical
    exact Computable.computablePred (hdef.decide.comp primrec_compileSpec0.to_comp)
  refine hpull.of_eq fun φ ↦ eval_compileSpec0 φ agreesMod4_defaultPow2Valuation

/-- **Theorem 6.2(a) [HEADLINE]** (`t:Eike`, `lmcs_final.tex` lines 2472, 2494–2536):
the first-order theory `T_0` of the three-sorted structure `S_0` (Kleene algebra `𝕂`, Presburger
arithmetic `(ℤ, 0, 1, +, -, ≤, kℤ)`, ordered field `(ℝ, 0, 1, +, -, ·, <)`, `iota : ℤ → ℝ`, and
`⌊log₂ |·|⌋ : ℝ → ℤ`) is decidable (`ComputablePred`). -/
theorem computablePred_specFormula0_sentence_truth :
    ComputablePred fun φ : SpecFormula ExtSig.empty ↦
      φ.IsClosed = true ∧ ∀ ρ : SpecEnv, φ.eval ExtInterp.empty ρ := by
  classical
  have hdec : Computable fun φ : SpecFormula ExtSig.empty ↦
      φ.IsClosed && decide (φ.eval ExtInterp.empty zeroSpecEnv) :=
    Primrec.and.to_comp.comp SpecFormula0.primrec_isClosed.to_comp
      computablePred_specFormula0_eval_zeroEnv.decide
  refine (Computable.computablePred (p := fun φ : SpecFormula ExtSig.empty ↦
      (φ.IsClosed && decide (φ.eval ExtInterp.empty zeroSpecEnv)) = true)
    (hdec.of_eq fun _ ↦ by simp)).of_eq fun φ ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun hcl ↦ (SpecFormula.eval_iff_forall_of_isClosed hcl).symm

theorem kleeneToReal_ff : kleeneToReal .ff = 0 := rfl
theorem kleeneToReal_uu : kleeneToReal .uu = 1 := rfl
theorem kleeneToReal_tt : kleeneToReal .tt = 2 := rfl

end CompileToRealPow2

end Papers.arxiv_1608_05787
