module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge P. Mukam, Victor K. Kuetche, Thomas
   B. Bouetou, "Generalized Darboux transformation and higher-order rogue wave solutions to the
   Manakov system", arXiv:1605.06132 (v1), https://arxiv.org/abs/1605.06132. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1605_06132.DarbouxCovariance
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Recursive Darboux Transformation at a Degenerate Spectral Parameter

Formalizes Section 2 (Equations (12)–(28)) of Mukam–Kuetche–Bouetou (`arXiv:1605.06132v1`):
1. Ordered noncommutative elementary symmetric polynomials `elemSymmMat` expanding the matrix
   pencil product `(ε I + T₁[N]) ⋯ (ε I + T₁[1])`.
2. The `k`-th degenerate Darboux jet formula
   `R₁[k] = R₁^{[0]} + ∑ T₁[j] R₁^{[1]} + ∑_{j>l} T₁[j] T₁[l] R₁^{[2]} + ⋯ + T₁[k]⋯T₁[1] R₁^{[k]}`
   (Equations (17), (21), and (25)) and the exact punctured limit theorem
   `lim_{ε → 0, ε ≠ 0} ε^{-k} (T[k](λ₁ + ε) ⋯ T[1](λ₁ + ε) R₁(λ₁ + ε)) = R₁[k]`.
3. Propagation of Taylor-jet solutions of the Manakov Lax pair under each Darboux step, proving
   by induction on `N` that `R₁[k]` solves the `k`-th dressed Lax pair at `λ₁` and that the
   `N`-step generalized recursive Darboux transformation `(u[N], v[N])` (Equations (26)–(28))
   preserves solutions of the focusing Manakov system.

## Main declarations

- `Papers.arxiv_1605_06132.elemSymmMat`,
  `Papers.arxiv_1605_06132.prod_add_eps_eq_sum_elemSymmMat`
- `Papers.arxiv_1605_06132.generalizedDarbouxJetVec`,
  `Papers.arxiv_1605_06132.generalizedDarbouxJetVec_zero`,
  `Papers.arxiv_1605_06132.generalizedDarbouxJetVec_one`,
  `Papers.arxiv_1605_06132.generalizedDarbouxJetVec_two`
- `Papers.arxiv_1605_06132.tendsto_generalizedDarboux_limit`

## Source correspondence

- `PRE.tex` (`arXiv:1605.06132v1`), Section 2 (Equations (12)–(28)).
-/

public section

namespace Papers.arxiv_1605_06132

open Complex Matrix Filter Asymptotics
open scoped Topology BigOperators

/-! ### Noncommutative Elementary Symmetric Matrix Polynomials -/

/-- Ordered noncommutative `m`-th elementary symmetric polynomial `e_m(A₁, …, A_k)` of a list
`[A₁, …, A_k]` of `3 × 3` complex matrices, summing all order-preserving `m`-fold products. -/
@[expose] def elemSymmMat : List (Matrix (Fin 3) (Fin 3) ℂ) → ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | A :: As, m + 1 => elemSymmMat As (m + 1) + A * elemSymmMat As m

@[simp]
theorem elemSymmMat_nil_zero : elemSymmMat [] 0 = 1 := rfl

@[simp]
theorem elemSymmMat_nil_succ (m : ℕ) : elemSymmMat [] (m + 1) = 0 := rfl

@[simp]
theorem elemSymmMat_zero (As : List (Matrix (Fin 3) (Fin 3) ℂ)) : elemSymmMat As 0 = 1 := by
  cases As <;> rfl

@[simp]
theorem elemSymmMat_cons_succ (A : Matrix (Fin 3) (Fin 3) ℂ)
    (As : List (Matrix (Fin 3) (Fin 3) ℂ)) (m : ℕ) :
    elemSymmMat (A :: As) (m + 1) = elemSymmMat As (m + 1) + A * elemSymmMat As m := rfl

/-- `elemSymmMat As m = 0` whenever `m` exceeds the length of `As`. -/
theorem elemSymmMat_eq_zero_of_lt_length :
    ∀ (As : List (Matrix (Fin 3) (Fin 3) ℂ)) {m : ℕ}, As.length < m → elemSymmMat As m = 0
  | [], 0, h => absurd h (Nat.not_lt_zero 0)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_lt_zero _)
  | _ :: As, m + 1, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    rw [elemSymmMat_cons_succ, elemSymmMat_eq_zero_of_lt_length As (Nat.lt_succ_of_lt h),
      elemSymmMat_eq_zero_of_lt_length As h, Matrix.mul_zero, add_zero]

/-- Top-degree identity `elemSymmMat As As.length = As.prod`. -/
theorem elemSymmMat_length :
    ∀ (As : List (Matrix (Fin 3) (Fin 3) ℂ)), elemSymmMat As As.length = As.prod
  | [] => rfl
  | A :: As => by
    simp only [List.length_cons, List.prod_cons, elemSymmMat_cons_succ]
    rw [elemSymmMat_eq_zero_of_lt_length As (Nat.lt_succ_self As.length), zero_add,
      elemSymmMat_length As]

/-- Expansion of the ordered pencil product `∏ (ε I + A_j)` into noncommutative elementary
symmetric matrix polynomials:
`((As.map fun A ↦ ε • I + A).prod) = ∑ m ∈ Finset.range (As.length + 1), ε^(k - m) • e_m(As)`. -/
theorem prod_add_eps_eq_sum_elemSymmMat (eps : ℂ) :
    ∀ (As : List (Matrix (Fin 3) (Fin 3) ℂ)),
      (As.map fun A ↦ eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A).prod =
        ∑ m ∈ Finset.range (As.length + 1),
          (eps ^ (As.length - m)) • elemSymmMat As m
  | [] => by simp
  | A :: As => by
    set k := As.length
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [prod_add_eps_eq_sum_elemSymmMat eps As, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Finset.smul_sum, Finset.mul_sum]
    have hs1 :
        (∑ x ∈ Finset.range (k + 1), eps • (eps ^ (k - x)) • elemSymmMat As x) =
          (eps ^ (k + 1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            ∑ m ∈ Finset.range k, (eps ^ (k - m)) • elemSymmMat As (m + 1) := by
      rw [Finset.sum_range_succ']
      have h0 : eps • (eps ^ (k - 0)) • elemSymmMat As 0 =
          (eps ^ (k + 1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [Nat.sub_zero, elemSymmMat_zero, smul_smul, ← pow_succ']
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hexp : eps * eps ^ (k - (m + 1)) = eps ^ (k - m) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [smul_smul, hexp]
    have hs2 :
        (∑ x ∈ Finset.range (k + 1), A * ((eps ^ (k - x)) • elemSymmMat As x)) =
          (∑ m ∈ Finset.range k, (eps ^ (k - m)) • (A * elemSymmMat As m)) +
            A * elemSymmMat As k := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_smul]
    have hrhs :
        (∑ m ∈ Finset.range (k + 1 + 1), (eps ^ (k + 1 - m)) • elemSymmMat (A :: As) m) =
          (eps ^ (k + 1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            (∑ m ∈ Finset.range k,
              (eps ^ (k - m)) • (elemSymmMat As (m + 1) + A * elemSymmMat As m)) +
            A * elemSymmMat As k := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, elemSymmMat_zero, Nat.add_sub_add_right, elemSymmMat_cons_succ]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul,
        elemSymmMat_eq_zero_of_lt_length As (Nat.lt_succ_self k), zero_add]
      abel
    rw [hs1, hs2, hrhs]
    have hcombine :
        (∑ m ∈ Finset.range k, (eps ^ (k - m)) • elemSymmMat As (m + 1)) +
          (∑ m ∈ Finset.range k, (eps ^ (k - m)) • (A * elemSymmMat As m)) =
        ∑ m ∈ Finset.range k,
          (eps ^ (k - m)) • (elemSymmMat As (m + 1) + A * elemSymmMat As m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_add]
    rw [← hcombine]
    abel

/-! ### Degenerate Darboux Jet Vector `R₁[k]` and Punctured Limit Theorem (Equations (17)–(25)) -/

/-- The `k`-th generalized Darboux jet vector `R₁[k]` (Section 2, Equation (25)), formed from a
descending list `Ts = [T₁[k], …, T₁[1]]` of `k` base-point Darboux matrices and the Taylor
coefficients `R_jet : ℕ → Fin 3 → ℂ` (`R₁^{[m]}`):
`R₁[k] = ∑_{m=0}^k e_m(T₁[k], …, T₁[1]) R₁^{[m]}`. -/
@[expose] def generalizedDarbouxJetVec (Ts : List (Matrix (Fin 3) (Fin 3) ℂ))
    (R_jet : ℕ → Fin 3 → ℂ) : Fin 3 → ℂ :=
  ∑ m ∈ Finset.range (Ts.length + 1), elemSymmMat Ts m *ᵥ R_jet m

/-- Definitional expansion of `generalizedDarbouxJetVec`. -/
theorem generalizedDarbouxJetVec_def (Ts : List (Matrix (Fin 3) (Fin 3) ℂ))
    (R_jet : ℕ → Fin 3 → ℂ) :
    generalizedDarbouxJetVec Ts R_jet =
      ∑ m ∈ Finset.range (Ts.length + 1), elemSymmMat Ts m *ᵥ R_jet m := rfl

/-- Step `0` specialization `R₁[0] = R₁^{[0]}`. -/
@[simp]
theorem generalizedDarbouxJetVec_zero (R_jet : ℕ → Fin 3 → ℂ) :
    generalizedDarbouxJetVec [] R_jet = R_jet 0 := by
  simp [generalizedDarbouxJetVec_def]

/-- Step `1` specialization `R₁[1] = R₁^{[0]} + T₁[1] R₁^{[1]}` (Section 2, Equation (17)). -/
theorem generalizedDarbouxJetVec_one (T1 : Matrix (Fin 3) (Fin 3) ℂ)
    (R_jet : ℕ → Fin 3 → ℂ) :
    generalizedDarbouxJetVec [T1] R_jet = R_jet 0 + T1 *ᵥ R_jet 1 := by
  simp [generalizedDarbouxJetVec_def, Finset.sum_range_succ]

/-- Step `2` specialization `R₁[2] = R₁^{[0]} + (T₁[2] + T₁[1]) R₁^{[1]} + (T₁[2] T₁[1]) R₁^{[2]}`
(Section 2, Equation (21)). -/
theorem generalizedDarbouxJetVec_two (T2 T1 : Matrix (Fin 3) (Fin 3) ℂ)
    (R_jet : ℕ → Fin 3 → ℂ) :
    generalizedDarbouxJetVec [T2, T1] R_jet =
      R_jet 0 + (T2 + T1) *ᵥ R_jet 1 + (T2 * T1) *ᵥ R_jet 2 := by
  rw [generalizedDarbouxJetVec_def]
  simp only [List.length_cons, List.length_nil]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [elemSymmMat_zero, Matrix.one_mulVec, elemSymmMat_cons_succ, elemSymmMat_nil_succ,
    zero_add, Matrix.mul_zero, Matrix.mul_one, add_assoc]
  congr 1
  rw [add_comm T1 T2]

/-- Inductive vanishing of every sub-leading Cauchy coefficient (`p < k`) in the expansion of
`∏_{j=1}^k (ε I + T₁[j])` acting on a Taylor jet `∑_{m=0}^k ε^m R^{[m]}`: when each dressed
base vector `R₁[j]` (`j < k`) is nonzero (so `T₁[j+1] R₁[j] = 0`), every sum
`∑_{m=0}^p e_{k - p + m}(Ts) R^{[m]}` (`p < k`) vanishes identically. -/
theorem elemSymmMat_cauchy_vanish_of_ker (lam1 : ℂ) (R_jet : ℕ → Fin 3 → ℂ) :
    ∀ (k : ℕ) (R_dressed : ℕ → Fin 3 → ℂ),
      (∀ j < k, R_dressed j =
        generalizedDarbouxJetVec
          ((List.range j).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) R_jet) →
      (∀ j < k, R_dressed j ≠ 0) →
      ∀ p < k,
        (∑ m ∈ Finset.range (p + 1),
          elemSymmMat
            ((List.range k).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1)
            (k - p + m) *ᵥ R_jet m) = 0
  | 0, _, _, _, p, hp => absurd hp (Nat.not_lt_zero p)
  | k + 1, R_dressed, hdressed, hne, p, hp => by
    let Ts := (List.range k).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1
    let Tk := darbouxMatrixAtBase (R_dressed k) lam1
    have hTs_len : Ts.length = k := by
      dsimp only [Ts]
      rw [List.length_map, List.length_reverse, List.length_range]
    have hTs_cons :
        ((List.range (k + 1)).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) =
          Tk :: Ts := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    rw [hTs_cons]
    have hdressed_k : ∀ j < k, R_dressed j =
        generalizedDarbouxJetVec
          ((List.range j).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) R_jet :=
      fun j hj ↦ hdressed j (Nat.lt_succ_of_lt hj)
    have hne_k : ∀ j < k, R_dressed j ≠ 0 :=
      fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    have hsplit :
        ∀ m ∈ Finset.range (p + 1),
          elemSymmMat (Tk :: Ts) (k + 1 - p + m) *ᵥ R_jet m =
            elemSymmMat Ts (k + 1 - p + m) *ᵥ R_jet m +
              Tk *ᵥ (elemSymmMat Ts (k - p + m) *ᵥ R_jet m) := by
      intro m _
      have hsub : k + 1 - p + m = (k - p + m) + 1 := by omega
      rw [hsub, elemSymmMat_cons_succ, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Matrix.mulVec_sum]
    have hterm2 :
        Tk *ᵥ (∑ m ∈ Finset.range (p + 1), elemSymmMat Ts (k - p + m) *ᵥ R_jet m) = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hplt | hpeq
      · rw [elemSymmMat_cauchy_vanish_of_ker lam1 R_jet k R_dressed hdressed_k hne_k p hplt,
          Matrix.mulVec_zero]
      · subst hpeq
        have hsum_k :
            (∑ m ∈ Finset.range (p + 1), elemSymmMat Ts (p - p + m) *ᵥ R_jet m) =
              R_dressed p := by
          rw [hdressed p (Nat.lt_succ_self p), generalizedDarbouxJetVec_def, hTs_len]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Nat.sub_self, Nat.zero_add]
        rw [hsum_k]
        exact darbouxMatrixAtBase_mulVec_self (hne p (Nat.lt_succ_self p)) lam1
    rw [hterm2, add_zero]
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.add_zero]
      have hgt0 : Ts.length < k + 1 := by omega
      rw [elemSymmMat_eq_zero_of_lt_length Ts hgt0, Matrix.zero_mulVec]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      have hqlt : q < k := Nat.succ_lt_succ_iff.mp hp
      rw [Finset.sum_range_succ]
      have htop :
          elemSymmMat Ts (k + 1 - (q + 1) + (q + 1)) *ᵥ R_jet (q + 1) = 0 := by
        have hgt : Ts.length < k + 1 - (q + 1) + (q + 1) := by omega
        rw [elemSymmMat_eq_zero_of_lt_length Ts hgt, Matrix.zero_mulVec]
      have hrest :
          (∑ x ∈ Finset.range (q + 1), elemSymmMat Ts (k + 1 - (q + 1) + x) *ᵥ R_jet x) =
            ∑ m ∈ Finset.range (q + 1), elemSymmMat Ts (k - q + m) *ᵥ R_jet m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 2
        omega
      rw [htop, add_zero, hrest]
      exact elemSymmMat_cauchy_vanish_of_ker lam1 R_jet k R_dressed hdressed_k hne_k q hqlt

/-- Exact polynomial identity for the action of `∏_{j=1}^k T[j](λ₁ + ε)` on the truncated
Taylor jet `∑_{m=0}^k ε^m R^{[m]}`: all powers `ε^0, …, ε^{k-1}` vanish identically, leaving
`ε^k R₁[k]` plus strictly higher-degree terms (`j < m ≤ k`). -/
theorem prod_darbouxMatrix_mulVec_jet_eq (lam1 eps : ℂ) (R_jet : ℕ → Fin 3 → ℂ)
    (k : ℕ) (R_dressed : ℕ → Fin 3 → ℂ)
    (hdressed : ∀ j < k, R_dressed j =
      generalizedDarbouxJetVec
        ((List.range j).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) R_jet)
    (hne : ∀ j < k, R_dressed j ≠ 0) :
    let Ts := (List.range k).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1
    (((List.range k).reverse.map fun m ↦
        darbouxMatrix (R_dressed m) lam1 (lam1 + eps)).prod) *ᵥ
      (∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m) =
    (eps ^ k) • generalizedDarbouxJetVec Ts R_jet +
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0 := by
  intro Ts
  have hmap :
      (((List.range k).reverse.map fun m ↦
          darbouxMatrix (R_dressed m) lam1 (lam1 + eps)).prod) =
        (Ts.map fun A ↦ eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A).prod := by
    simp only [Ts, List.map_map, Function.comp_def, darbouxMatrix_add_eps]
  have hlen : Ts.length = k := by
    dsimp only [Ts]
    rw [List.length_map, List.length_reverse, List.length_range]
  rw [hmap, prod_add_eps_eq_sum_elemSymmMat, hlen, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul, ← pow_add]
  have hsplit_pair :
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        (eps ^ (y + (k - x))) • (elemSymmMat Ts x *ᵥ R_jet y)) =
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        if y < x then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) +
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        if x = y then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) +
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        if x < y then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · simp [hlt, ne_of_gt hlt, not_lt_of_gt hlt, Nat.add_comm]
    · simp [Nat.add_comm]
    · simp [not_lt_of_gt hgt, ne_of_lt hgt, hgt, Nat.add_comm]
  rw [hsplit_pair]
  congr 1
  have hdiag :
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        if x = y then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) =
      (eps ^ k) • generalizedDarbouxJetVec Ts R_jet := by
    rw [generalizedDarbouxJetVec_def, hlen, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_ite_eq]
    simp [hj, Nat.sub_add_cancel hjk]
  have hsub :
      (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
        if y < x then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) = 0 := by
    have hrew :
        (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
          if y < x then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) =
        ∑ p ∈ Finset.range k,
          (eps ^ p) • (∑ m ∈ Finset.range (p + 1), elemSymmMat Ts (k - p + m) *ᵥ R_jet m) := by
      have h1 :
          (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
            if y < x then (eps ^ (k - x + y)) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) =
          ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
            ∑ p ∈ Finset.range k,
              if y < x ∧ k - x + y = p then
                (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
              else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs with hmj
        · have hmem : k - j + m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (k - j + m)]
          · simp [hmj]
          · intro p _ hpne
            simp [hpne.symm]
          · intro hnot
            exact absurd hmem hnot
        · symm
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp [hmj]
      rw [h1]
      have hswap1 :
          (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
            ∑ p ∈ Finset.range k,
              if y < x ∧ k - x + y = p then
                (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
              else 0) =
          ∑ p ∈ Finset.range k, ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
            if y < x ∧ k - x + y = p then
              (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
            else 0 := by
        calc
          (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
              ∑ p ∈ Finset.range k,
                if y < x ∧ k - x + y = p then
                  (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
                else 0)
            = ∑ x ∈ Finset.range (k + 1), ∑ p ∈ Finset.range k, ∑ y ∈ Finset.range (k + 1),
                if y < x ∧ k - x + y = p then
                  (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
                else 0 := by
                  refine Finset.sum_congr rfl fun _ _ ↦ ?_
                  exact Finset.sum_comm
          _ = ∑ p ∈ Finset.range k, ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
                if y < x ∧ k - x + y = p then
                  (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y)
                else 0 := Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpk : p < k := Finset.mem_range.mp hp
      have hpull :
          (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
            if y < x ∧ k - x + y = p then (eps ^ p) • (elemSymmMat Ts x *ᵥ R_jet y) else 0) =
          (eps ^ p) • ∑ y ∈ Finset.range (k + 1), ∑ x ∈ Finset.range (k + 1),
            if y < x ∧ k - x + y = p then elemSymmMat Ts x *ᵥ R_jet y else 0 := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hpull]
      congr 1
      have hinner :
          (∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            if m < j ∧ k - j + m = p then elemSymmMat Ts j *ᵥ R_jet m else 0) =
          ∑ m ∈ Finset.range (k + 1),
            if m ≤ p then elemSymmMat Ts (k - p + m) *ᵥ R_jet m else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hmp
        · have hmem : k - p + m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (k - p + m)]
          · simp [show m < k - p + m by omega, show k - (k - p + m) + m = p by omega]
          · intro j hj hjne
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [show ¬(m < j ∧ k - j + m = p) by omega]
          · intro hnot
            exact absurd hmem hnot
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [show ¬(m < j ∧ k - j + m = p) by omega]
      have hsub_range : (Finset.range (k + 1)).filter (· ≤ p) = Finset.range (p + 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hinner, ← Finset.sum_filter, hsub_range]
    rw [hrew]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [elemSymmMat_cauchy_vanish_of_ker lam1 R_jet k R_dressed hdressed hne p
      (Finset.mem_range.mp hp), smul_zero]
  rw [hsub, zero_add, hdiag]

/-! ### Degenerate Limit Theorem (Section 2, Equations (17), (21), (25)) -/

/-- Punctured-neighborhood limit theorem for the `k`-th generalized Darboux transformation
(Section 2, Equations (17), (21), and (25)): if `R_fn : ℂ → Fin 3 → ℂ` has Taylor expansion
`R_fn ε = ∑_{m=0}^k ε^m R^{[m]} + o(ε^k)` as `ε → 0` (`ε ≠ 0`) and each intermediate dressed
vector `R₁[j]` (`j < k`) is nonzero, then
`lim_{ε → 0, ε ≠ 0} ε^{-k} • (∏_{j=1}^k T[j](λ₁ + ε)) R_fn(ε) = R₁[k]`. -/
theorem tendsto_generalizedDarboux_limit {lam1 : ℂ} {R_fn : ℂ → Fin 3 → ℂ}
    {R_jet : ℕ → Fin 3 → ℂ} {k : ℕ}
    (hTaylor :
      (fun eps : ℂ ↦ R_fn eps - ∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m)
        =o[𝓝[{(0 : ℂ)}ᶜ] 0] fun eps : ℂ ↦ eps ^ k)
    (R_dressed : ℕ → Fin 3 → ℂ)
    (hdressed : ∀ j < k, R_dressed j =
      generalizedDarbouxJetVec
        ((List.range j).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) R_jet)
    (hne : ∀ j < k, R_dressed j ≠ 0) :
    Tendsto
      (fun eps : ℂ ↦
        (eps ^ k)⁻¹ •
          (((List.range k).reverse.map fun m ↦
              darbouxMatrix (R_dressed m) lam1 (lam1 + eps)).prod *ᵥ R_fn eps))
      (𝓝[{(0 : ℂ)}ᶜ] 0)
      (𝓝 (generalizedDarbouxJetVec
        ((List.range k).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1) R_jet)) := by
  let Ts := (List.range k).reverse.map fun m ↦ darbouxMatrixAtBase (R_dressed m) lam1
  let M : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun eps ↦
    ((List.range k).reverse.map fun m ↦ darbouxMatrix (R_dressed m) lam1 (lam1 + eps)).prod
  let P_jet : ℂ → Fin 3 → ℂ := fun eps ↦ ∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m
  have hM_entry_cont (i j : Fin 3) : Continuous (fun eps : ℂ ↦ M eps i j) := by
    have hM_cont : Continuous M := by
      have hlist : ∀ L : List ℕ,
          Continuous (fun eps : ℂ ↦
            (L.map fun m ↦ darbouxMatrix (R_dressed m) lam1 (lam1 + eps)).prod) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.prod_nil]
          exact continuous_const
        | cons m L ih =>
          simp only [List.map_cons, List.prod_cons]
          have hhead :
              Continuous (fun eps : ℂ ↦ darbouxMatrix (R_dressed m) lam1 (lam1 + eps)) := by
            have heq : (fun eps : ℂ ↦ darbouxMatrix (R_dressed m) lam1 (lam1 + eps)) =
                fun eps : ℂ ↦
                  eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) + darbouxMatrixAtBase (R_dressed m) lam1 :=
              funext fun eps ↦ darbouxMatrix_add_eps (R_dressed m) lam1 eps
            rw [heq]
            exact (continuous_id.smul continuous_const).add continuous_const
          exact hhead.mul ih
      exact hlist (List.range k).reverse
    exact (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
  have h_hi_tendsto :
      Tendsto
        (fun eps : ℂ ↦
          (eps ^ k)⁻¹ •
            (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
              if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0))
        (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
    have ht0 : Tendsto
        (fun eps : ℂ ↦
          ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
            if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0)
        (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
      have hsum_t :
          Tendsto
            (fun eps : ℂ ↦
              ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
                if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0)
            (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
        have h_term (j m : ℕ) :
            Tendsto
              (fun eps : ℂ ↦
                if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0)
              (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
          split_ifs with hjm
          · have hpos : m - j ≠ 0 := by omega
            have hpow : Tendsto (fun eps : ℂ ↦ eps ^ (m - j)) (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
              have h0 := (continuous_pow (m - j)).continuousAt (x := (0 : ℂ)).tendsto.mono_left
                (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
              rwa [zero_pow hpos] at h0
            simpa using hpow.smul_const (elemSymmMat Ts j *ᵥ R_jet m)
          · exact tendsto_const_nhds
        have h_inner (j : ℕ) (S : Finset ℕ) :
            Tendsto
              (fun eps : ℂ ↦
                ∑ m ∈ S,
                  if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0)
              (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert m s hm ih =>
            simp only [Finset.sum_insert hm]
            simpa using (h_term j m).add ih
        have h_outer (S : Finset ℕ) :
            Tendsto
              (fun eps : ℂ ↦
                ∑ j ∈ S, ∑ m ∈ Finset.range (k + 1),
                  if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0)
              (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            simpa using (h_inner j (Finset.range (k + 1))).add ih
        exact h_outer (Finset.range (k + 1))
      exact hsum_t
    have hev :
        (fun eps : ℂ ↦
          (eps ^ k)⁻¹ •
            (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
              if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0))
          =ᶠ[𝓝[{(0 : ℂ)}ᶜ] 0]
        (fun eps : ℂ ↦
          ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
            if j < m then (eps ^ (m - j)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0) := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      have heps0 : eps ≠ 0 := Set.mem_compl_singleton_iff.mp heps
      have hpow0 : eps ^ k ≠ 0 := pow_ne_zero k heps0
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hjm
      · rw [smul_smul, show k - j + m = k + (m - j) by omega, pow_add,
          inv_mul_cancel_left₀ hpow0]
      · rw [smul_zero]
    rw [tendsto_congr' hev]
    exact ht0
  have h_rem_tendsto :
      Tendsto
        (fun eps : ℂ ↦ (eps ^ k)⁻¹ • (M eps *ᵥ (R_fn eps - P_jet eps)))
        (𝓝[{(0 : ℂ)}ᶜ] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hM_bdd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ eps : ℂ in 𝓝[{(0 : ℂ)}ᶜ] 0,
        ∀ v : Fin 3 → ℂ, ‖M eps *ᵥ v‖ ≤ C * ‖v‖ := by
      let B : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, ‖M 0 i j‖
      have hB_pos : 0 < B := by
        have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M 0 i j‖ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      have h_all : ∀ᶠ eps : ℂ in 𝓝 0, ∀ i j : Fin 3, ‖M eps i j‖ ≤ B := by
        rw [eventually_all]
        intro i
        rw [eventually_all]
        intro j
        have hlt : ∀ᶠ eps : ℂ in 𝓝 0, ‖M eps i j‖ < B := by
          have hle0 : ‖M 0 i j‖ < B := by
            have hle_j : ‖M 0 i j‖ ≤ ∑ j' : Fin 3, ‖M 0 i j'‖ :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
            have hle_i : (∑ j' : Fin 3, ‖M 0 i j'‖) ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, ‖M 0 i' j'‖ :=
              Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ i)
            linarith
          exact (continuous_norm.comp (hM_entry_cont i j)).continuousAt.eventually
            (gt_mem_nhds hle0)
        exact hlt.mono fun _ h ↦ h.le
      have h_all_within : ∀ᶠ eps : ℂ in 𝓝[{(0 : ℂ)}ᶜ] 0, ∀ i j : Fin 3, ‖M eps i j‖ ≤ B :=
        nhdsWithin_le_nhds h_all
      refine ⟨9 * B, by positivity, h_all_within.mono fun eps hMeps v ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h0 : ‖M eps i 0 * v 0‖ ≤ B * ‖v‖ :=
        (norm_mul _ _).trans_le (mul_le_mul (hMeps i 0) (norm_le_pi_norm v 0)
          (norm_nonneg _) hB_pos.le)
      have h1 : ‖M eps i 1 * v 1‖ ≤ B * ‖v‖ :=
        (norm_mul _ _).trans_le (mul_le_mul (hMeps i 1) (norm_le_pi_norm v 1)
          (norm_nonneg _) hB_pos.le)
      have h2 : ‖M eps i 2 * v 2‖ ≤ B * ‖v‖ :=
        (norm_mul _ _).trans_le (mul_le_mul (hMeps i 2) (norm_le_pi_norm v 2)
          (norm_nonneg _) hB_pos.le)
      have htri :
          ‖M eps i 0 * v 0 + M eps i 1 * v 1 + M eps i 2 * v 2‖ ≤
            ‖M eps i 0 * v 0‖ + ‖M eps i 1 * v 1‖ + ‖M eps i 2 * v 2‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith
    rcases hM_bdd with ⟨C, hC_pos, hC_ev⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h_o := (isLittleO_iff.mp hTaylor) (div_pos (half_pos hδ) hC_pos)
    filter_upwards [self_mem_nhdsWithin, hC_ev, h_o] with eps heps hMeps hRem
    have heps0 : eps ≠ 0 := Set.mem_compl_singleton_iff.mp heps
    have hpow0 : ‖eps ^ k‖ ≠ 0 := norm_ne_zero_iff.mpr (pow_ne_zero k heps0)
    dsimp only [P_jet]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, norm_inv]
    have hstep1 :
        ‖eps ^ k‖⁻¹ * ‖M eps *ᵥ (R_fn eps - ∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m)‖ ≤
          ‖eps ^ k‖⁻¹ * (C * ‖R_fn eps - ∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m‖) :=
      mul_le_mul_of_nonneg_left (hMeps _) (inv_nonneg.mpr (norm_nonneg _))
    have hstep2 :
        ‖eps ^ k‖⁻¹ * (C * ‖R_fn eps - ∑ m ∈ Finset.range (k + 1), (eps ^ m) • R_jet m‖) ≤
          ‖eps ^ k‖⁻¹ * (C * (((δ / 2) / C) * ‖eps ^ k‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRem hC_pos.le) (inv_nonneg.mpr (norm_nonneg _))
    have hsimp : ‖eps ^ k‖⁻¹ * (C * (((δ / 2) / C) * ‖eps ^ k‖)) = δ / 2 := by
      field_simp [hC_pos.ne', hpow0]
    exact (hstep1.trans hstep2).trans_lt (by rw [hsimp]; linarith)
  have h_decomp :
      (fun eps : ℂ ↦ (eps ^ k)⁻¹ • (M eps *ᵥ R_fn eps))
        =ᶠ[𝓝[{(0 : ℂ)}ᶜ] 0]
      (fun eps : ℂ ↦
        generalizedDarbouxJetVec Ts R_jet +
          (eps ^ k)⁻¹ •
            (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
              if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0) +
          (eps ^ k)⁻¹ • (M eps *ᵥ (R_fn eps - P_jet eps))) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have heps0 : eps ≠ 0 := Set.mem_compl_singleton_iff.mp heps
    have hpow0 : eps ^ k ≠ 0 := pow_ne_zero k heps0
    have hdecomp_v : R_fn eps = P_jet eps + (R_fn eps - P_jet eps) := by
      dsimp only [P_jet]
      abel
    calc
      (eps ^ k)⁻¹ • (M eps *ᵥ R_fn eps)
        = (eps ^ k)⁻¹ • (M eps *ᵥ (P_jet eps + (R_fn eps - P_jet eps))) := by
            rw [← hdecomp_v]
      _ = (eps ^ k)⁻¹ • (M eps *ᵥ P_jet eps) +
            (eps ^ k)⁻¹ • (M eps *ᵥ (R_fn eps - P_jet eps)) := by
            rw [Matrix.mulVec_add, smul_add]
      _ = generalizedDarbouxJetVec Ts R_jet +
            (eps ^ k)⁻¹ •
              (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
                if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0) +
            (eps ^ k)⁻¹ • (M eps *ᵥ (R_fn eps - P_jet eps)) := by
            dsimp only [M, P_jet, Ts]
            rw [prod_darbouxMatrix_mulVec_jet_eq lam1 eps R_jet k R_dressed hdressed hne,
              smul_add, inv_smul_smul₀ hpow0]
  rw [tendsto_congr' h_decomp]
  have hlim :
      Tendsto
        (fun eps : ℂ ↦
          generalizedDarbouxJetVec Ts R_jet +
            (eps ^ k)⁻¹ •
              (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
                if j < m then (eps ^ (k - j + m)) • (elemSymmMat Ts j *ᵥ R_jet m) else 0) +
            (eps ^ k)⁻¹ • (M eps *ᵥ (R_fn eps - P_jet eps)))
        (𝓝[{(0 : ℂ)}ᶜ] 0)
        (𝓝 ((generalizedDarbouxJetVec Ts R_jet + 0) + 0)) :=
    ((tendsto_const_nhds (x := generalizedDarbouxJetVec Ts R_jet)).add h_hi_tendsto).add
      h_rem_tendsto
  rwa [add_zero, add_zero] at hlim

end Papers.arxiv_1605_06132
