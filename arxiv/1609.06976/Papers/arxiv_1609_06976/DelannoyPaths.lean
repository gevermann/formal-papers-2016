module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "Matrices about the lattice
   paths", arXiv:1609.06976v1, https://arxiv.org/abs/1609.06976v1. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Schroder
public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial
public import PaperLib.Combinatorics.Enumerative.Delannoy

/-!
# HVD-Lattice Paths, Delannoy Numbers, and Matrix Factorization

Formalization of Section 4 of Jishe Feng, "Matrices about the lattice paths"
(`arXiv:1609.06976v1`), proved under standard Lean axioms on `Combinatorics.delannoyPaths`,
`Nat.delannoyNumber`, `Nat.trinomial`, and `Matrix.pascal`:

1. **HVD-lattice paths and last-step recurrence**: boundary counts along the axes, symmetry,
   and the last-step decomposition `g(k, r) = g(k, r - 1) + g(k - 1, r) + g(k - 1, r - 1)`.
2. **Closed-form Delannoy representations**:
   - Trinomial, multinomial, and factorial-quotient sum
     `∑ r ≤ min p q, (p+q-r)! / ((p-r)!(q-r)!r!)`.
   - Asymmetric binomial sum `∑ α ≤ p, p.choose α * (q + α).choose p`.
   - Weighted central binomial sum `∑ α ≤ min p q, p.choose α * q.choose α * 2 ^ α`.
3. **Matrix factorization**: construction of the symmetric Delannoy matrix `delannoyMatrix R n`
   and proof of `delannoyMatrix R n = Matrix.pascal R n * diagonal (2 ^ ·) * (Matrix.pascal R n)ᵀ`.

## Main declarations

- `Papers.arxiv_1609_06976.delannoyMatrix`
- `Papers.arxiv_1609_06976.card_delannoyPaths_last_step_recurrence`
- `Papers.arxiv_1609_06976.delannoy_trinomial_sum`
- `Papers.arxiv_1609_06976.delannoy_multinomial_sum`
- `Papers.arxiv_1609_06976.delannoy_factorial_div_sum`
- `Papers.arxiv_1609_06976.delannoy_factorial_rat_sum`
- `Papers.arxiv_1609_06976.delannoy_choose_add_sum`
- `Papers.arxiv_1609_06976.delannoy_choose_mul_two_pow_sum`
- `Papers.arxiv_1609_06976.delannoyMatrix_eq_pascal_mul_diag_mul_transpose`

## Source correspondence

- `main.tex` (`arXiv:1609.06976v1`, Section 4):
  - Boundary & Eq. (13): `delannoyPath_count_zero_right`,
    `delannoyPath_count_zero_left`, `card_delannoyPaths_last_step_recurrence`.
  - Table 3 & matrix $K$: `delannoyMatrix`, `delannoyMatrix_symm`, `table3_delannoy_witnesses`.
  - Theorem 6 (Eq. (14)): `delannoy_trinomial_sum`, `delannoy_multinomial_sum`,
    `delannoy_factorial_div_sum`, `delannoy_factorial_rat_sum`.
  - Theorem 7 (Eq. (15)): `delannoy_choose_add_sum`.
  - Theorem 8 (Eq. (16)): `delannoy_choose_mul_two_pow_sum`.
  - Proposition 9 (Eq. (17)): `delannoyMatrix_eq_pascal_mul_diag_mul_transpose`.
-/

@[expose] public section

open PaperLib
open scoped Matrix Nat

namespace Papers.arxiv_1609_06976

/-! ### Last-step recurrence and symmetric Delannoy matrix -/

private lemma append_singleton_inj_del {a : Combinatorics.DelannoyStep} :
    Function.Injective (fun t : List Combinatorics.DelannoyStep ↦ t ++ [a]) := by
  intro t₁ t₂ h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, true_and] at hr
  exact List.reverse_inj.mp hr

private lemma append_singleton_ne_of_ne {a b : Combinatorics.DelannoyStep} (hab : a ≠ b)
    (t₁ t₂ : List Combinatorics.DelannoyStep) : t₁ ++ [a] ≠ t₂ ++ [b] := by
  intro h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hr
  exact hab hr.1

/-- Boundary count of HVD-lattice paths along the vertical axis (`r = 0`). -/
theorem delannoyPath_count_zero_right (k : ℕ) : (Combinatorics.delannoyPaths k 0).card = 1 :=
  Combinatorics.card_delannoyPaths_zero_right k

/-- Boundary count of HVD-lattice paths along the horizontal axis (`k = 0`). -/
theorem delannoyPath_count_zero_left (r : ℕ) : (Combinatorics.delannoyPaths 0 r).card = 1 :=
  Combinatorics.card_delannoyPaths_zero_left r

/-- Symmetry of HVD-lattice path counts: `g(k, r) = g(r, k)`. -/
theorem delannoyPath_count_comm (k r : ℕ) :
    (Combinatorics.delannoyPaths k r).card = (Combinatorics.delannoyPaths r k).card := by
  rw [Combinatorics.card_delannoyPaths_eq_delannoyNumber,
    Combinatorics.card_delannoyPaths_eq_delannoyNumber, Nat.delannoyNumber_comm]

/-- Last-step recurrence for HVD-lattice paths when `1 ≤ k` and `1 ≤ r`: every path to `(k, r)`
arrives via a final step `.east`, `.north`, or `.northEast`. -/
theorem card_delannoyPaths_last_step_recurrence {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (Combinatorics.delannoyPaths k r).card =
      (Combinatorics.delannoyPaths k (r - 1)).card +
        (Combinatorics.delannoyPaths (k - 1) r).card +
        (Combinatorics.delannoyPaths (k - 1) (r - 1)).card := by
  let sE : Finset (List Combinatorics.DelannoyStep) :=
    (Combinatorics.delannoyPaths k (r - 1)).image (· ++ [.east])
  let sN : Finset (List Combinatorics.DelannoyStep) :=
    (Combinatorics.delannoyPaths (k - 1) r).image (· ++ [.north])
  let sNE : Finset (List Combinatorics.DelannoyStep) :=
    (Combinatorics.delannoyPaths (k - 1) (r - 1)).image (· ++ [.northEast])
  have hunion : Combinatorics.delannoyPaths k r = (sE ∪ sN) ∪ sNE := by
    ext w
    simp only [sE, sN, sNE, Finset.mem_union, Finset.mem_image, Combinatorics.mem_delannoyPaths]
    cases w using List.reverseRecOn with
    | nil =>
      simp only [List.count_nil, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
        exists_false, or_self, iff_false, not_and]
      intro h _
      omega
    | append_singleton t s =>
      cases s with
      | east =>
        constructor
        · rintro ⟨hN, hE⟩
          left; left
          refine ⟨t, ⟨?_, ?_⟩, rfl⟩
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hN
            exact hN
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hE
            omega
        · rintro ((⟨t', ⟨htN, htE⟩, ht⟩ | ⟨t', _, ht⟩) | ⟨t', _, ht⟩)
          · have hteq : t' = t := append_singleton_inj_del ht
            subst hteq
            simp only [List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, add_zero] at htN htE ⊢
            exact ⟨htN, by omega⟩
          · exact (append_singleton_ne_of_ne (by decide : Combinatorics.DelannoyStep.north ≠ .east)
              t' t ht).elim
          · exact (append_singleton_ne_of_ne
              (by decide : Combinatorics.DelannoyStep.northEast ≠ .east) t' t ht).elim
      | north =>
        constructor
        · rintro ⟨hN, hE⟩
          left; right
          refine ⟨t, ⟨?_, ?_⟩, rfl⟩
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hN
            omega
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hE
            exact hE
        · rintro ((⟨t', _, ht⟩ | ⟨t', ⟨htN, htE⟩, ht⟩) | ⟨t', _, ht⟩)
          · exact (append_singleton_ne_of_ne (by decide : Combinatorics.DelannoyStep.east ≠ .north)
              t' t ht).elim
          · have hteq : t' = t := append_singleton_inj_del ht
            subst hteq
            simp only [List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, add_zero] at htN htE ⊢
            exact ⟨by omega, htE⟩
          · exact (append_singleton_ne_of_ne
              (by decide : Combinatorics.DelannoyStep.northEast ≠ .north) t' t ht).elim
      | northEast =>
        constructor
        · rintro ⟨hN, hE⟩
          right
          refine ⟨t, ⟨?_, ?_⟩, rfl⟩
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hN
            omega
          · simp only [List.count_append, List.count_singleton, beq_iff_eq,
              reduceCtorEq, ↓reduceIte, add_zero] at hE
            omega
        · rintro ((⟨t', _, ht⟩ | ⟨t', _, ht⟩) | ⟨t', ⟨htN, htE⟩, ht⟩)
          · exact (append_singleton_ne_of_ne
              (by decide : Combinatorics.DelannoyStep.east ≠ .northEast) t' t ht).elim
          · exact (append_singleton_ne_of_ne
              (by decide : Combinatorics.DelannoyStep.north ≠ .northEast) t' t ht).elim
          · have hteq : t' = t := append_singleton_inj_del ht
            subst hteq
            simp only [List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, add_zero] at htN htE ⊢
            exact ⟨by omega, by omega⟩
  have hdEN : Disjoint sE sN := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, h⟩
    exact append_singleton_ne_of_ne (by decide : Combinatorics.DelannoyStep.north ≠ .east) t₂ t₁ h
  have hdENE : Disjoint (sE ∪ sN) sNE := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩
    rcases Finset.mem_union.mp h1 with hE | hN
    · rcases Finset.mem_image.mp hE with ⟨t₁, _, h⟩
      exact append_singleton_ne_of_ne (by decide : Combinatorics.DelannoyStep.east ≠ .northEast)
        t₁ t₂ h
    · rcases Finset.mem_image.mp hN with ⟨t₁, _, h⟩
      exact append_singleton_ne_of_ne (by decide : Combinatorics.DelannoyStep.north ≠ .northEast)
        t₁ t₂ h
  rw [hunion, Finset.card_union_of_disjoint hdENE, Finset.card_union_of_disjoint hdEN,
    Finset.card_image_of_injective _ (append_singleton_inj_del (a := .east)),
    Finset.card_image_of_injective _ (append_singleton_inj_del (a := .north)),
    Finset.card_image_of_injective _ (append_singleton_inj_del (a := .northEast))]

/-- The `n × n` symmetric Delannoy matrix `K_n` over a semiring `R`, whose `(i, j)` entry is
the number of HVD-lattice paths from `(0, 0)` to `(i, j)`. -/
def delannoyMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((Combinatorics.delannoyPaths i j).card : R)

/-- Definitional unfolding lemma for `delannoyMatrix`. -/
theorem delannoyMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    delannoyMatrix R n =
      Matrix.of fun (i j : Fin n) ↦ ((Combinatorics.delannoyPaths i j).card : R) :=
  rfl

/-- Entrywise evaluation of `delannoyMatrix`. -/
@[simp, grind =]
theorem delannoyMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (i j : Fin n) :
    delannoyMatrix R n i j = ((Combinatorics.delannoyPaths i j).card : R) :=
  rfl

/-- Symmetry of `delannoyMatrix`: `(delannoyMatrix R n)ᵀ = delannoyMatrix R n`. -/
theorem delannoyMatrix_symm (R : Type*) [Semiring R] (n : ℕ) :
    (delannoyMatrix R n)ᵀ = delannoyMatrix R n := by
  ext i j
  simp [delannoyPath_count_comm]

/-- Representative Table 3 entries for HVD-lattice path counts. -/
theorem table3_delannoy_witnesses :
    (Combinatorics.delannoyPaths 2 2).card = 13 ∧
      (Combinatorics.delannoyPaths 3 3).card = 63 ∧
      (Combinatorics.delannoyPaths 4 4).card = 321 ∧
      (Combinatorics.delannoyPaths 6 6).card = 8989 := by
  simp only [Combinatorics.card_delannoyPaths_eq_delannoyNumber, Nat.delannoyNumber_def]
  decide

/-! ### Closed-form representations of Delannoy numbers -/

private lemma trinomial_add_add_succ (a b r : ℕ) :
    Nat.trinomial (a + b + r + 1) a b =
      (if a = 0 then 0 else Nat.trinomial (a + b + r) (a - 1) b) +
        (if b = 0 then 0 else Nat.trinomial (a + b + r) a (b - 1)) +
        Nat.trinomial (a + b + r) a b := by
  cases a with
  | zero =>
    cases b with
    | zero => simp
    | succ b' =>
      simp only [zero_add, reduceCtorEq, ↓reduceIte, Nat.trinomial_zero_left,
        Nat.succ_sub_one]
      rw [Nat.choose_succ_succ, add_comm]
  | succ a' =>
    cases b with
    | zero =>
      simp only [add_zero, reduceCtorEq, ↓reduceIte, Nat.trinomial_zero_right,
        Nat.succ_sub_one]
      rw [Nat.choose_succ_succ, add_comm]
    | succ b' =>
      simp only [reduceCtorEq, ↓reduceIte, Nat.succ_sub_one]
      have hpos : 0 < (a' + 1)! * (b' + 1)! * (r + 1)! := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hle0 : (a' + 1) + (b' + 1) ≤ (a' + 1) + (b' + 1) + r + 1 := by omega
      have hle1 : a' + (b' + 1) ≤ (a' + 1) + (b' + 1) + r := by omega
      have hle2 : (a' + 1) + b' ≤ (a' + 1) + (b' + 1) + r := by omega
      have hle3 : (a' + 1) + (b' + 1) ≤ (a' + 1) + (b' + 1) + r := by omega
      have hm0 := Nat.trinomial_mul_factorial_eq_factorial hle0
      have hm1 := Nat.trinomial_mul_factorial_eq_factorial hle1
      have hm2 := Nat.trinomial_mul_factorial_eq_factorial hle2
      have hm3 := Nat.trinomial_mul_factorial_eq_factorial hle3
      have hsub0 : (a' + 1) + (b' + 1) + r + 1 - (a' + 1) - (b' + 1) = r + 1 := by omega
      have hsub1 : (a' + 1) + (b' + 1) + r - a' - (b' + 1) = r + 1 := by omega
      have hsub2 : (a' + 1) + (b' + 1) + r - (a' + 1) - b' = r + 1 := by omega
      have hsub3 : (a' + 1) + (b' + 1) + r - (a' + 1) - (b' + 1) = r := by omega
      rw [hsub0] at hm0
      rw [hsub1] at hm1
      rw [hsub2] at hm2
      rw [hsub3] at hm3
      have hfa : (a' + 1)! = (a' + 1) * a' ! := Nat.factorial_succ a'
      have hfb : (b' + 1)! = (b' + 1) * b' ! := Nat.factorial_succ b'
      have hfr : (r + 1)! = (r + 1) * r ! := Nat.factorial_succ r
      have hft : ((a' + 1) + (b' + 1) + r + 1)! =
          ((a' + 1) + (b' + 1) + r + 1) * ((a' + 1) + (b' + 1) + r)! := by
        rw [Nat.factorial_succ]
      have hadd1 : Nat.trinomial ((a' + 1) + (b' + 1) + r) a' (b' + 1) *
          ((a' + 1)! * (b' + 1)! * (r + 1)!) =
          (a' + 1) * ((a' + 1) + (b' + 1) + r)! := by
        calc
          Nat.trinomial ((a' + 1) + (b' + 1) + r) a' (b' + 1) *
              ((a' + 1)! * (b' + 1)! * (r + 1)!)
            = (a' + 1) * (Nat.trinomial ((a' + 1) + (b' + 1) + r) a' (b' + 1) *
                a' ! * (b' + 1)! * (r + 1)!) := by rw [hfa]; ring
          _ = (a' + 1) * ((a' + 1) + (b' + 1) + r)! := by rw [hm1]
      have hadd2 : Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) b' *
          ((a' + 1)! * (b' + 1)! * (r + 1)!) =
          (b' + 1) * ((a' + 1) + (b' + 1) + r)! := by
        calc
          Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) b' *
              ((a' + 1)! * (b' + 1)! * (r + 1)!)
            = (b' + 1) * (Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) b' *
                (a' + 1)! * b' ! * (r + 1)!) := by rw [hfb]; ring
          _ = (b' + 1) * ((a' + 1) + (b' + 1) + r)! := by rw [hm2]
      have hadd3 : Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) (b' + 1) *
          ((a' + 1)! * (b' + 1)! * (r + 1)!) =
          (r + 1) * ((a' + 1) + (b' + 1) + r)! := by
        calc
          Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) (b' + 1) *
              ((a' + 1)! * (b' + 1)! * (r + 1)!)
            = (r + 1) * (Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) (b' + 1) *
                (a' + 1)! * (b' + 1)! * r !) := by rw [hfr]; ring
          _ = (r + 1) * ((a' + 1) + (b' + 1) + r)! := by rw [hm3]
      calc
        Nat.trinomial (a' + 1 + (b' + 1) + r + 1) (a' + 1) (b' + 1) *
            ((a' + 1)! * (b' + 1)! * (r + 1)!)
          = Nat.trinomial ((a' + 1) + (b' + 1) + r + 1) (a' + 1) (b' + 1) *
              (a' + 1)! * (b' + 1)! * (r + 1)! := by ring
        _ = ((a' + 1) + (b' + 1) + r + 1)! := hm0
        _ = ((a' + 1) + (b' + 1) + r + 1) * ((a' + 1) + (b' + 1) + r)! := hft
        _ = (a' + 1) * ((a' + 1) + (b' + 1) + r)! +
              (b' + 1) * ((a' + 1) + (b' + 1) + r)! +
              (r + 1) * ((a' + 1) + (b' + 1) + r)! := by ring
        _ = Nat.trinomial ((a' + 1) + (b' + 1) + r) a' (b' + 1) *
                ((a' + 1)! * (b' + 1)! * (r + 1)!) +
              Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) b' *
                ((a' + 1)! * (b' + 1)! * (r + 1)!) +
              Nat.trinomial ((a' + 1) + (b' + 1) + r) (a' + 1) (b' + 1) *
                ((a' + 1)! * (b' + 1)! * (r + 1)!) := by
            rw [← hadd1, ← hadd2, ← hadd3]
        _ = (Nat.trinomial (a' + 1 + (b' + 1) + r) a' (b' + 1) +
              Nat.trinomial (a' + 1 + (b' + 1) + r) (a' + 1) b' +
              Nat.trinomial (a' + 1 + (b' + 1) + r) (a' + 1) (b' + 1)) *
              ((a' + 1)! * (b' + 1)! * (r + 1)!) := by
            ring

private def delannoyTrinomSum (p q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (min p q + 1), Nat.trinomial (p + q - r) (p - r) (q - r)

private lemma delannoyTrinomSum_zero_left (q : ℕ) : delannoyTrinomSum 0 q = 1 := by
  simp [delannoyTrinomSum]

private lemma delannoyTrinomSum_zero_right (p : ℕ) : delannoyTrinomSum p 0 = 1 := by
  simp [delannoyTrinomSum]

private lemma delannoyTrinomSum_succ_succ (p q : ℕ) :
    delannoyTrinomSum (p + 1) (q + 1) =
      delannoyTrinomSum (p + 1) q + delannoyTrinomSum p (q + 1) + delannoyTrinomSum p q := by
  have hr0 :
      Nat.trinomial (p + 1 + (q + 1)) (p + 1) (q + 1) =
        Nat.trinomial (p + q + 1) p (q + 1) + Nat.trinomial (p + q + 1) (p + 1) q := by
    have h0 : p + 1 + (q + 1) - (p + 1) = q + 1 := by omega
    have h1 : p + q + 1 - p = q + 1 := by omega
    have h2 : p + q + 1 - (p + 1) = q := by omega
    rw [Nat.trinomial_def (p + 1 + (q + 1)) (p + 1) (q + 1), h0, Nat.choose_self, mul_one,
      Nat.trinomial_def (p + q + 1) p (q + 1), Nat.trinomial_def (p + q + 1) (p + 1) q,
      h1, h2, Nat.choose_self, Nat.choose_self, mul_one, mul_one,
      show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
  have h1 :
      delannoyTrinomSum (p + 1) (q + 1) =
        Nat.trinomial (p + 1 + (q + 1)) (p + 1) (q + 1) +
          ∑ r ∈ Finset.range (min p q + 1), Nat.trinomial (p + q + 1 - r) (p - r) (q - r) := by
    rw [delannoyTrinomSum, show min (p + 1) (q + 1) + 1 = (min p q + 1) + 1 by omega,
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show p + 1 + (q + 1) - (r + 1) = p + q + 1 - r by omega]
  have h2 :
      delannoyTrinomSum (p + 1) q =
        Nat.trinomial (p + q + 1) (p + 1) q +
          ∑ r ∈ Finset.range (min p q + 1),
            (if q - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r) (q - r - 1)) := by
    rw [delannoyTrinomSum, show p + 1 + q = p + q + 1 by omega,
      Finset.sum_range_succ', Nat.sub_zero, add_comm]
    congr 1
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hmin : min (p + 1) q ≤ min p q + 1 := by omega
      have hsum :
          (∑ r ∈ Finset.range (min p q + 1),
              if q - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r) (q - r - 1)) =
            ∑ r ∈ Finset.range (min (p + 1) q),
              Nat.trinomial (p + q + 1 - (r + 1)) (p + 1 - (r + 1)) (q - (r + 1)) := by
        have hsub : Finset.range (min (p + 1) q) ⊆ Finset.range (min p q + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrlt : r < min (p + 1) q := Finset.mem_range.mp hr
          have hqr : q - r ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hqr h).elim),
            show p + q + 1 - (r + 1) = p + q - r by omega,
            Nat.succ_sub_succ_eq_sub, show q - (r + 1) = q - r - 1 by omega]
        · intro r hr hnot
          simp only [Finset.mem_range, not_lt] at hr hnot
          have hqr : q - r = 0 := by omega
          simp [hqr]
      exact hsum.symm
  have h3 :
      delannoyTrinomSum p (q + 1) =
        Nat.trinomial (p + q + 1) p (q + 1) +
          ∑ r ∈ Finset.range (min p q + 1),
            (if p - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r - 1) (q - r)) := by
    rw [delannoyTrinomSum, show p + (q + 1) = p + q + 1 by omega,
      Finset.sum_range_succ', Nat.sub_zero, add_comm]
    congr 1
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hsum :
          (∑ r ∈ Finset.range (min p q + 1),
              if p - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r - 1) (q - r)) =
            ∑ r ∈ Finset.range (min p (q + 1)),
              Nat.trinomial (p + q + 1 - (r + 1)) (p - (r + 1)) (q + 1 - (r + 1)) := by
        have hsub : Finset.range (min p (q + 1)) ⊆ Finset.range (min p q + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrlt : r < min p (q + 1) := Finset.mem_range.mp hr
          have hpr : p - r ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hpr h).elim),
            show p + q + 1 - (r + 1) = p + q - r by omega,
            Nat.succ_sub_succ_eq_sub, show p - (r + 1) = p - r - 1 by omega]
        · intro r hr hnot
          simp only [Finset.mem_range, not_lt] at hr hnot
          have hpr : p - r = 0 := by omega
          simp [hpr]
      exact hsum.symm
  have hmid :
      (∑ r ∈ Finset.range (min p q + 1), Nat.trinomial (p + q + 1 - r) (p - r) (q - r)) =
        (∑ r ∈ Finset.range (min p q + 1),
            if q - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r) (q - r - 1)) +
          (∑ r ∈ Finset.range (min p q + 1),
            if p - r = 0 then 0 else Nat.trinomial (p + q - r) (p - r - 1) (q - r)) +
          delannoyTrinomSum p q := by
    rw [delannoyTrinomSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hstep := trinomial_add_add_succ (p - r) (q - r) r
    have he1 : p - r + (q - r) + r + 1 = p + q + 1 - r := by omega
    have he2 : p - r + (q - r) + r = p + q - r := by omega
    rw [he1, he2] at hstep
    omega
  rw [h1, h2, h3, hr0, hmid]
  ring

/-- Trinomial expansion of the Delannoy / HVD-lattice path count:
`g(p, q) = ∑ r ≤ min p q, Nat.trinomial (p + q - r) (p - r) (q - r)`. -/
theorem delannoy_trinomial_sum (p q : ℕ) :
    (Combinatorics.delannoyPaths p q).card =
      ∑ r ∈ Finset.range (min p q + 1), Nat.trinomial (p + q - r) (p - r) (q - r) := by
  change (Combinatorics.delannoyPaths p q).card = delannoyTrinomSum p q
  induction p generalizing q with
  | zero => simp [delannoyTrinomSum_zero_left]
  | succ p ihp =>
    induction q with
    | zero => simp [delannoyTrinomSum_zero_right]
    | succ q ihq =>
      rw [Combinatorics.card_delannoyPaths_succ_succ, delannoyTrinomSum_succ_succ, ihq,
        ihp (q + 1), ihp q]

/-- Multinomial expansion of the Delannoy / HVD-lattice path count:
`g(p, q) = ∑ r ≤ min p q, Nat.multinomial Finset.univ ![p - r, q - r, r]`. -/
theorem delannoy_multinomial_sum (p q : ℕ) :
    (Combinatorics.delannoyPaths p q).card =
      ∑ r ∈ Finset.range (min p q + 1), Nat.multinomial Finset.univ ![p - r, q - r, r] := by
  rw [delannoy_trinomial_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle : (p - r) + (q - r) ≤ p + q - r := by omega
  have hsub : p + q - r - (p - r) - (q - r) = r := by omega
  rw [Nat.trinomial_eq_multinomial hle, hsub]

/-- Factorial-quotient expansion over `ℕ` for HVD-lattice path counts:
`g(p, q) = ∑ r ≤ min p q, (p + q - r)! / ((p - r)! * (q - r)! * r!)`. -/
theorem delannoy_factorial_div_sum (p q : ℕ) :
    (Combinatorics.delannoyPaths p q).card =
      ∑ r ∈ Finset.range (min p q + 1), (p + q - r)! / ((p - r)! * (q - r)! * r !) := by
  rw [delannoy_trinomial_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle : (p - r) + (q - r) ≤ p + q - r := by omega
  have hsub : p + q - r - (p - r) - (q - r) = r := by omega
  rw [Nat.trinomial_eq_factorial_div hle, hsub]

/-- Factorial-quotient expansion over `ℚ` for HVD-lattice path counts:
`g(p, q) = ∑ r ≤ min p q, (p + q - r)! / ((p - r)! * (q - r)! * r!)`. -/
theorem delannoy_factorial_rat_sum (p q : ℕ) :
    ((Combinatorics.delannoyPaths p q).card : ℚ) =
      ∑ r ∈ Finset.range (min p q + 1),
        ((p + q - r)! : ℚ) / (((p - r)! : ℚ) * ((q - r)! : ℚ) * (r ! : ℚ)) := by
  rw [delannoy_trinomial_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle : (p - r) + (q - r) ≤ p + q - r := by omega
  have hsub : p + q - r - (p - r) - (q - r) = r := by omega
  have hm := congrArg (Nat.cast : ℕ → ℚ) (Nat.trinomial_mul_factorial_eq_factorial hle)
  rw [hsub] at hm
  push_cast at hm
  have hpos : (((p - r)! : ℚ) * ((q - r)! : ℚ) * (r ! : ℚ)) ≠ 0 := by positivity
  rw [eq_div_iff hpos]
  linarith

private def delannoyChooseAddSum (p q : ℕ) : ℕ :=
  ∑ α ∈ Finset.range (p + 1), p.choose α * (q + α).choose p

private lemma delannoyChooseAddSum_zero_left (q : ℕ) : delannoyChooseAddSum 0 q = 1 := by
  simp [delannoyChooseAddSum]

private lemma delannoyChooseAddSum_zero_right (p : ℕ) : delannoyChooseAddSum p 0 = 1 := by
  rw [delannoyChooseAddSum, Finset.sum_range_succ]
  have h0 : ∑ α ∈ Finset.range p, p.choose α * (0 + α).choose p = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hlt : α < p := Finset.mem_range.mp hα
    rw [zero_add, Nat.choose_eq_zero_of_lt hlt, mul_zero]
  rw [h0, zero_add, zero_add, Nat.choose_self, mul_one]

private lemma delannoyChooseAddSum_succ_succ (p q : ℕ) :
    delannoyChooseAddSum (p + 1) (q + 1) =
      delannoyChooseAddSum (p + 1) q + delannoyChooseAddSum p (q + 1) +
        delannoyChooseAddSum p q := by
  rw [delannoyChooseAddSum, delannoyChooseAddSum, delannoyChooseAddSum, delannoyChooseAddSum]
  have hsplit :
      ∑ α ∈ Finset.range (p + 1 + 1), (p + 1).choose α * (q + 1 + α).choose (p + 1) =
        (∑ α ∈ Finset.range (p + 1 + 1), (p + 1).choose α * (q + α).choose p) +
          ∑ α ∈ Finset.range (p + 1 + 1), (p + 1).choose α * (q + α).choose (p + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show q + 1 + α = (q + α) + 1 by omega, Nat.choose_succ_succ (q + α) p, mul_add]
  have hpascal :
      ∑ α ∈ Finset.range (p + 1 + 1), (p + 1).choose α * (q + α).choose p =
        q.choose p +
          ∑ α ∈ Finset.range (p + 1),
            (p.choose α + p.choose (α + 1)) * (q + (α + 1)).choose p := by
    rw [Finset.sum_range_succ' (fun α ↦ (p + 1).choose α * (q + α).choose p) (p + 1)]
    simp only [Nat.choose_zero_right, one_mul, add_zero]
    rw [add_comm _ (q.choose p)]
    refine congrArg (q.choose p + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [Nat.choose_succ_succ]
  have hsplit2 :
      ∑ α ∈ Finset.range (p + 1),
          (p.choose α + p.choose (α + 1)) * (q + (α + 1)).choose p =
        (∑ α ∈ Finset.range (p + 1), p.choose α * (q + 1 + α).choose p) +
          ∑ α ∈ Finset.range (p + 1), p.choose (α + 1) * (q + (α + 1)).choose p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [add_mul, show q + (α + 1) = q + 1 + α by omega]
  have hshift :
      q.choose p + ∑ α ∈ Finset.range (p + 1), p.choose (α + 1) * (q + (α + 1)).choose p =
        ∑ α ∈ Finset.range (p + 1), p.choose α * (q + α).choose p := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p), zero_mul, add_zero,
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, add_zero]
    rw [add_comm]
  rw [hsplit, hpascal, hsplit2]
  linarith

/-- Asymmetric binomial representation of HVD-lattice path counts:
`g(p, q) = ∑ α ≤ p, p.choose α * (q + α).choose p`. -/
theorem delannoy_choose_add_sum (p q : ℕ) :
    (Combinatorics.delannoyPaths p q).card =
      ∑ α ∈ Finset.range (p + 1), p.choose α * (q + α).choose p := by
  change (Combinatorics.delannoyPaths p q).card = delannoyChooseAddSum p q
  induction p generalizing q with
  | zero => simp [delannoyChooseAddSum_zero_left]
  | succ p ihp =>
    induction q with
    | zero => simp [delannoyChooseAddSum_zero_right]
    | succ q ihq =>
      rw [Combinatorics.card_delannoyPaths_succ_succ, delannoyChooseAddSum_succ_succ, ihq,
        ihp (q + 1), ihp q]

/-- Weighted central binomial representation of HVD-lattice path counts:
`g(p, q) = ∑ α ≤ min p q, p.choose α * q.choose α * 2 ^ α`. -/
theorem delannoy_choose_mul_two_pow_sum (p q : ℕ) :
    (Combinatorics.delannoyPaths p q).card =
      ∑ α ∈ Finset.range (min p q + 1), p.choose α * q.choose α * 2 ^ α := by
  rw [Combinatorics.card_delannoyPaths_eq_delannoyNumber, Nat.delannoyNumber_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Pascal-diagonal-Pascal decomposition of the Delannoy matrix `K_n` over any commutative
semiring `R`:
`delannoyMatrix R n = Matrix.pascal R n * diagonal (2 ^ ·) * (Matrix.pascal R n)ᵀ`. -/
theorem delannoyMatrix_eq_pascal_mul_diag_mul_transpose (R : Type*) [CommSemiring R] (n : ℕ) :
    delannoyMatrix R n =
      Matrix.pascal R n * Matrix.diagonal (fun k : Fin n ↦ (2 : R) ^ (k : ℕ)) *
        (Matrix.pascal R n)ᵀ := by
  rw [Matrix.pascal_mul_diagonal_mul_transpose]
  ext i j
  simp [Combinatorics.card_delannoyPaths_eq_delannoyNumber]

end Papers.arxiv_1609_06976

end
