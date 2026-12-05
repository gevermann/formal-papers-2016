module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic

/-!
# Right-Identity Kronecker Cancellation Helpers

This module builds directly on `Matrix.kroneckerReindex` and `Matrix.semiTensor` from
`PaperLib.LinearAlgebra.SemiTensorProduct.Basic`
to establish right-identity block-entry formulas, injectivity of `(· ⊗ₗ I_s)` (`0 < s`), and coprime
right-identity cancellation (`A ⊗ₗ I_s = B ⊗ₗ I_t` with `Nat.Coprime s t`).

## Main declarations

* `Papers.arxiv_1608_01578.kroneckerReindex_one_kroneckerReindex_one`: collapsing nested
  right-identity Kronecker factors `(A ⊗ₗ I_s) ⊗ₗ I_t` into `A ⊗ₗ I_{s * t}`.
* `Papers.arxiv_1608_01578.kroneckerReindex_one_injective`: right-tensoring with `I_s` (`0 < s`)
  is injective.
* `Papers.arxiv_1608_01578.exists_eq_kroneckerReindex_one_of_coprime`: if `A ⊗ₗ I_s` and
  `B ⊗ₗ I_t` agree up to dimension cast for coprime `s, t > 0`, then `B = C ⊗ₗ I_s` for an
  explicit matrix `C`.

## Source correspondence

Supports the right-identity Kronecker equivalence arguments of
`basis.tex` (`arXiv:1608.01578v1`), Section 1 (Definition 5, Theorem 8).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section RightIdentityKronecker
variable {R : Type*} {m n : ℕ}

/-- Entrywise formula for `kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R)` on
`finProdFinEquiv`. -/
theorem kroneckerReindex_one_apply_finProdFinEquiv [Semiring R] {s : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (u : Fin s) (j : Fin n) (v : Fin s) :
    kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R)
        (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      if u = v then A i j else 0 := by
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply]
  split_ifs <;> simp

/-- Collapsing nested right identity Kronecker factors `(A ⊗ₗ I_s) ⊗ₗ I_t` into `A ⊗ₗ I_{s * t}`. -/
theorem kroneckerReindex_one_kroneckerReindex_one [Semiring R] {s t : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R))
        (1 : Matrix (Fin t) (Fin t) R)).submatrix
        (Fin.cast (Nat.mul_assoc m s t).symm) (Fin.cast (Nat.mul_assoc n s t).symm) =
      kroneckerReindex A (1 : Matrix (Fin (s * t)) (Fin (s * t)) R) := by
  have hassoc :
      (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R))
          (1 : Matrix (Fin t) (Fin t) R)).submatrix
          (Fin.cast (Nat.mul_assoc m s t).symm) (Fin.cast (Nat.mul_assoc n s t).symm) =
        kroneckerReindex A
          (kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin t) (Fin t) R)) :=
    kroneckerReindex_assoc A (1 : Matrix (Fin s) (Fin s) R) (1 : Matrix (Fin t) (Fin t) R)
  rw [hassoc, kroneckerReindex_one_one]

/-- Right-tensoring with a nonempty identity matrix `I_s` (`0 < s`) is injective. -/
theorem kroneckerReindex_one_injective [Semiring R] {s : ℕ} (hs : 0 < s) :
    Function.Injective
      (fun A : Matrix (Fin m) (Fin n) R ↦
        kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R)) := by
  intro A B hAB
  ext i j
  have h := congr_fun (congr_fun hAB (finProdFinEquiv (i, ⟨0, hs⟩))) (finProdFinEquiv (j, ⟨0, hs⟩))
  simpa only [kroneckerReindex_one_apply_finProdFinEquiv, ↓reduceIte] using h

/-- `A ⊗ₗ I_s = 0` iff `A = 0` whenever `0 < s`. -/
@[simp]
theorem kroneckerReindex_one_eq_zero_iff [Semiring R] {s : ℕ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ kroneckerReindex_one_injective hs (h.trans (kroneckerReindex_zero_left _).symm),
    fun h ↦ by simp [h]⟩

/-- Off-diagonal entries of `B ⊗ₗ I_s` vanish whenever row and column remainders modulo `s`
differ. -/
theorem kroneckerReindex_one_eq_zero_of_mod_ne [Semiring R] {s : ℕ}
    (B : Matrix (Fin m) (Fin n) R) (i : Fin (m * s)) (j : Fin (n * s))
    (hmod : i.1 % s ≠ j.1 % s) :
    kroneckerReindex B (1 : Matrix (Fin s) (Fin s) R) i j = 0 := by
  obtain ⟨⟨i₁, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, v⟩, rfl⟩ := finProdFinEquiv.surjective j
  have huv : u ≠ v := by
    intro h
    apply hmod
    simp [finProdFinEquiv, h]
  rw [kroneckerReindex_one_apply_finProdFinEquiv]
  simp [huv]

/-- Bound `a * t + x < m * t` from `a < m` and `x < t`. -/
theorem mul_add_lt_mul {a m t x : ℕ} (ha : a < m) (hx : x < t) : a * t + x < m * t := by
  have h1 : a + 1 ≤ m := ha
  have h2 : (a + 1) * t ≤ m * t := Nat.mul_le_mul_right t h1
  have h3 : (a + 1) * t = a * t + t := by ring
  omega

/-- Diagonal-block entries of `B ⊗ₗ I_s` recover `B`. -/
theorem kroneckerReindex_one_mul_add [Semiring R] {s : ℕ} (B : Matrix (Fin m) (Fin n) R)
    (a : Fin m) (b : Fin n) (u : Fin s) :
    kroneckerReindex B (1 : Matrix (Fin s) (Fin s) R)
      ⟨a.1 * s + u.1, mul_add_lt_mul a.2 u.2⟩
      ⟨b.1 * s + u.1, mul_add_lt_mul b.2 u.2⟩ = B a b := by
  have hi : finProdFinEquiv (a, u) = ⟨a.1 * s + u.1, mul_add_lt_mul a.2 u.2⟩ := by
    ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
  have hj : finProdFinEquiv (b, u) = ⟨b.1 * s + u.1, mul_add_lt_mul b.2 u.2⟩ := by
    ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
  rw [← hi, ← hj, kroneckerReindex_one_apply_finProdFinEquiv]
  simp

/-- Diagonal-block entry equality for `B ⊗ₗ I_s` from propositional `ℕ` index decompositions. -/
theorem kroneckerReindex_one_entry_eq [Semiring R] {s : ℕ} (B : Matrix (Fin m) (Fin n) R)
    (a : Fin m) (b : Fin n) (u : Fin s) (i : Fin (m * s)) (j : Fin (n * s))
    (hi : i.1 = a.1 * s + u.1) (hj : j.1 = b.1 * s + u.1) :
    kroneckerReindex B (1 : Matrix (Fin s) (Fin s) R) i j = B a b := by
  have hi' : i = ⟨a.1 * s + u.1, mul_add_lt_mul a.2 u.2⟩ := Fin.ext hi
  have hj' : j = ⟨b.1 * s + u.1, mul_add_lt_mul b.2 u.2⟩ := Fin.ext hj
  subst hi'; subst hj'
  exact kroneckerReindex_one_mul_add B a b u

end RightIdentityKronecker

section CoprimeFactorization
variable {R : Type*} [Semiring R]

private lemma coprime_dvd_of_mul_eq {s t p m : ℕ} (hcop : Nat.Coprime s t) (h : m * s = p * t) :
    s ∣ p :=
  hcop.dvd_of_dvd_mul_right ⟨m, by linarith⟩

private lemma pred_div_eq_of_not_dvd {N t : ℕ} (ht : 0 < t) (hN : 0 < N) (hdvd : ¬ t ∣ N) :
    (N - 1) / t = N / t := by
  have h1 := Nat.div_add_mod N t
  have h2 := Nat.div_add_mod (N - 1) t
  have hm1 : N % t < t := Nat.mod_lt N ht
  have hm2 : (N - 1) % t < t := Nat.mod_lt (N - 1) ht
  have hm0 : 0 < N % t := Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
  have hle : (N - 1) / t ≤ N / t := Nat.div_le_div_right (Nat.sub_le N 1)
  by_contra hne
  have hlt : (N - 1) / t + 1 ≤ N / t := by omega
  have hmul : t * ((N - 1) / t + 1) ≤ t * (N / t) := Nat.mul_le_mul_left t hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private lemma pred_mod_eq_iff_mod_eq {N M t : ℕ} (ht : 0 < t) (hN : 0 < N) (hM : 0 < M)
    (hdN : ¬ t ∣ N) (hdM : ¬ t ∣ M) :
    (N - 1) % t = (M - 1) % t ↔ N % t = M % t := by
  have h1 := Nat.div_add_mod N t
  have h2 := Nat.div_add_mod (N - 1) t
  have h3 := Nat.div_add_mod M t
  have h4 := Nat.div_add_mod (M - 1) t
  have hmN : 0 < N % t := Nat.pos_of_ne_zero fun h ↦ hdN (Nat.dvd_of_mod_eq_zero h)
  have hmM : 0 < M % t := Nat.pos_of_ne_zero fun h ↦ hdM (Nat.dvd_of_mod_eq_zero h)
  rw [pred_div_eq_of_not_dvd ht hN hdN] at h2
  rw [pred_div_eq_of_not_dvd ht hM hdM] at h4
  omega

private lemma coprime_left_step {m n p q s t m₀ n₀ : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hcop : Nat.Coprime s t)
    (hm : m = m₀ * t) (hn : n = n₀ * t) (hp : p = s * m₀) (hq : q = s * n₀)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (hentry : ∀ (i j : ℕ) (hi1 : i < m * s) (hj1 : j < n * s)
      (hi2 : i < p * t) (hj2 : j < q * t),
      kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨i, hi1⟩ ⟨j, hj1⟩ =
        kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨i, hi2⟩ ⟨j, hj2⟩)
    (a : Fin m₀) (b : Fin n₀) (x : ℕ) (hx : x + 1 < t) :
    A ⟨a.1 * t + x, hm ▸ mul_add_lt_mul a.2 (Nat.lt_of_succ_lt hx)⟩
      ⟨b.1 * t + x, hn ▸ mul_add_lt_mul b.2 (Nat.lt_of_succ_lt hx)⟩ =
    A ⟨a.1 * t + (x + 1), hm ▸ mul_add_lt_mul a.2 hx⟩
      ⟨b.1 * t + (x + 1), hn ▸ mul_add_lt_mul b.2 hx⟩ := by
  obtain ⟨N, hN_def⟩ : ∃ N, N = (a.1 * t + (x + 1)) * s := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = (b.1 * t + (x + 1)) * s := ⟨_, rfl⟩
  have hnot_dvd_N : ¬ (t ∣ N) := by
    intro hdvd
    have hdvd2 : t ∣ (x + 1) * s := by
      have hsplit : N = (a.1 * s) * t + (x + 1) * s := by rw [hN_def]; ring
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right ⟨a.1 * s, by ring⟩).mp hdvd
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos x) hx (hcop.symm.dvd_of_dvd_mul_right hdvd2)
  have hnot_dvd_M : ¬ (t ∣ M) := by
    intro hdvd
    have hdvd2 : t ∣ (x + 1) * s := by
      have hsplit : M = (b.1 * s) * t + (x + 1) * s := by rw [hM_def]; ring
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right ⟨b.1 * s, by ring⟩).mp hdvd
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos x) hx (hcop.symm.dvd_of_dvd_mul_right hdvd2)
  have hN_pos : 0 < N := by rw [hN_def]; exact Nat.mul_pos (Nat.succ_pos _) hs
  have hM_pos : 0 < M := by rw [hM_def]; exact Nat.mul_pos (Nat.succ_pos _) hs
  have hN_eq : N - 1 = (a.1 * t + x) * s + (s - 1) := by
    have : N = (a.1 * t + x) * s + s := by rw [hN_def]; ring
    omega
  have hM_eq : M - 1 = (b.1 * t + x) * s + (s - 1) := by
    have : M = (b.1 * t + x) * s + s := by rw [hM_def]; ring
    omega
  have hN_lt1 : N < m * s := by
    rw [hN_def]; exact Nat.mul_lt_mul_of_pos_right (hm ▸ mul_add_lt_mul a.2 hx) hs
  have hM_lt1 : M < n * s := by
    rw [hM_def]; exact Nat.mul_lt_mul_of_pos_right (hn ▸ mul_add_lt_mul b.2 hx) hs
  have hpt : m * s = p * t := by rw [hm, hp]; ring
  have hqt : n * s = q * t := by rw [hn, hq]; ring
  have hN_lt2 : N < p * t := hpt ▸ hN_lt1
  have hM_lt2 : M < q * t := hqt ▸ hM_lt1
  have hN1_lt1 : N - 1 < m * s := Nat.lt_of_le_of_lt (Nat.sub_le N 1) hN_lt1
  have hM1_lt1 : M - 1 < n * s := Nat.lt_of_le_of_lt (Nat.sub_le M 1) hM_lt1
  have hN1_lt2 : N - 1 < p * t := Nat.lt_of_le_of_lt (Nat.sub_le N 1) hN_lt2
  have hM1_lt2 : M - 1 < q * t := Nat.lt_of_le_of_lt (Nat.sub_le M 1) hM_lt2
  have h1 := hentry (N - 1) (M - 1) hN1_lt1 hM1_lt1 hN1_lt2 hM1_lt2
  have h2 := hentry N M hN_lt1 hM_lt1 hN_lt2 hM_lt2
  have hA1 : kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨N - 1, hN1_lt1⟩ ⟨M - 1, hM1_lt1⟩ =
      A ⟨a.1 * t + x, hm ▸ mul_add_lt_mul a.2 (Nat.lt_of_succ_lt hx)⟩
        ⟨b.1 * t + x, hn ▸ mul_add_lt_mul b.2 (Nat.lt_of_succ_lt hx)⟩ :=
    kroneckerReindex_one_entry_eq A _ _ ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
      ⟨N - 1, hN1_lt1⟩ ⟨M - 1, hM1_lt1⟩ hN_eq hM_eq
  have hA2 : kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨N, hN_lt1⟩ ⟨M, hM_lt1⟩ =
      A ⟨a.1 * t + (x + 1), hm ▸ mul_add_lt_mul a.2 hx⟩
        ⟨b.1 * t + (x + 1), hn ▸ mul_add_lt_mul b.2 hx⟩ :=
    kroneckerReindex_one_entry_eq A _ _ ⟨0, hs⟩ ⟨N, hN_lt1⟩ ⟨M, hM_lt1⟩
      (by simp [hN_def]) (by simp [hM_def])
  have hB1 : kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨N - 1, hN1_lt2⟩ ⟨M - 1, hM1_lt2⟩ =
      kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨N, hN_lt2⟩ ⟨M, hM_lt2⟩ := by
    simp only [kroneckerReindex_apply, Fin.divNat, Matrix.one_apply, Fin.ext_iff]
    congr 1
    · congr 1
      · ext; exact pred_div_eq_of_not_dvd ht hN_pos hnot_dvd_N
      · ext; exact pred_div_eq_of_not_dvd ht hM_pos hnot_dvd_M
    · exact if_congr (pred_mod_eq_iff_mod_eq ht hN_pos hM_pos hnot_dvd_N hnot_dvd_M) rfl rfl
  rw [← hA1, h1, hB1, ← h2, hA2]

private lemma coprime_left_const {m n p q s t m₀ n₀ : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hcop : Nat.Coprime s t)
    (hm : m = m₀ * t) (hn : n = n₀ * t) (hp : p = s * m₀) (hq : q = s * n₀)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (hentry : ∀ (i j : ℕ) (hi1 : i < m * s) (hj1 : j < n * s)
      (hi2 : i < p * t) (hj2 : j < q * t),
      kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨i, hi1⟩ ⟨j, hj1⟩ =
        kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨i, hi2⟩ ⟨j, hj2⟩)
    (a : Fin m₀) (b : Fin n₀) (x : ℕ) (hx : x < t) :
    A ⟨a.1 * t + x, hm ▸ mul_add_lt_mul a.2 hx⟩ ⟨b.1 * t + x, hn ▸ mul_add_lt_mul b.2 hx⟩ =
      A ⟨a.1 * t, hm ▸ mul_add_lt_mul a.2 ht⟩ ⟨b.1 * t, hn ▸ mul_add_lt_mul b.2 ht⟩ := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [← coprime_left_step hs ht hcop hm hn hp hq A B hentry a b x hx, ih (Nat.lt_of_succ_lt hx)]

/-- If `A ⊗ₗ I_s = B ⊗ₗ I_t` (up to `Fin.cast`) with `Nat.Coprime s t` and `0 < s, t`,
then `B = C ⊗ₗ I_s` for an explicit smaller matrix `C`. -/
theorem exists_eq_kroneckerReindex_one_of_coprime {m n p q s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hcop : Nat.Coprime s t)
    (hrow : m * s = p * t) (hcol : n * s = q * t)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (heq : (kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R)).submatrix
        (Fin.cast hrow.symm) (Fin.cast hcol.symm) =
      kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R)) :
    ∃ (m₀ n₀ : ℕ) (hp : p = m₀ * s) (hq : q = n₀ * s) (C : Matrix (Fin m₀) (Fin n₀) R),
      B = (kroneckerReindex C (1 : Matrix (Fin s) (Fin s) R)).submatrix
        (Fin.cast hp) (Fin.cast hq) := by
  obtain ⟨m₀, rfl⟩ := coprime_dvd_of_mul_eq hcop hrow
  obtain ⟨n₀, rfl⟩ := coprime_dvd_of_mul_eq hcop hcol
  have hm_eq : m = m₀ * t := Nat.eq_of_mul_eq_mul_right hs (by linarith)
  have hn_eq : n = n₀ * t := Nat.eq_of_mul_eq_mul_right hs (by linarith)
  have hentry : ∀ (i j : ℕ) (hi1 : i < m * s) (hj1 : j < n * s)
      (hi2 : i < s * m₀ * t) (hj2 : j < s * n₀ * t),
      kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨i, hi1⟩ ⟨j, hj1⟩ =
        kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨i, hi2⟩ ⟨j, hj2⟩ := by
    intro i j hi1 hj1 hi2 hj2
    have h := congr_fun (congr_fun heq ⟨i, hi2⟩) ⟨j, hj2⟩
    simpa only [Matrix.submatrix_apply, Fin.cast_mk] using h
  let C : Matrix (Fin m₀) (Fin n₀) R := Matrix.of fun a b ↦
    B ⟨a.1 * s, mul_comm m₀ s ▸ mul_add_lt_mul a.2 hs⟩
      ⟨b.1 * s, mul_comm n₀ s ▸ mul_add_lt_mul b.2 hs⟩
  refine ⟨m₀, n₀, mul_comm s m₀, mul_comm s n₀, C, ?_⟩
  ext i j
  have hi_lt : i.1 < m₀ * s := by have := i.2; linarith
  have hj_lt : j.1 < n₀ * s := by have := j.2; linarith
  obtain ⟨⟨a, u⟩, hiu⟩ := finProdFinEquiv.surjective (⟨i.1, hi_lt⟩ : Fin (m₀ * s))
  obtain ⟨⟨b, v⟩, hjv⟩ := finProdFinEquiv.surjective (⟨j.1, hj_lt⟩ : Fin (n₀ * s))
  have hi_val : i.1 = a.1 * s + u.1 := by
    have := congr_arg Fin.val hiu
    simp only [finProdFinEquiv, Equiv.coe_fn_mk] at this
    linarith
  have hj_val : j.1 = b.1 * s + v.1 := by
    have := congr_arg Fin.val hjv
    simp only [finProdFinEquiv, Equiv.coe_fn_mk] at this
    linarith
  simp only [Matrix.submatrix_apply]
  have hcast_i : Fin.cast (mul_comm s m₀) i = ⟨i.1, hi_lt⟩ := rfl
  have hcast_j : Fin.cast (mul_comm s n₀) j = ⟨j.1, hj_lt⟩ := rfl
  rw [hcast_i, hcast_j]
  obtain ⟨I, hI_def⟩ : ∃ I, I = i.1 * t := ⟨_, rfl⟩
  obtain ⟨J, hJ_def⟩ : ∃ J, J = j.1 * t := ⟨_, rfl⟩
  have hI_lt2 : I < s * m₀ * t := by rw [hI_def]; exact Nat.mul_lt_mul_of_pos_right i.2 ht
  have hJ_lt2 : J < s * n₀ * t := by rw [hJ_def]; exact Nat.mul_lt_mul_of_pos_right j.2 ht
  have hI_lt1 : I < m * s := hrow ▸ hI_lt2
  have hJ_lt1 : J < n * s := hcol ▸ hJ_lt2
  have hB_val := hentry I J hI_lt1 hJ_lt1 hI_lt2 hJ_lt2
  have hB_rhs : kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R) ⟨I, hI_lt2⟩ ⟨J, hJ_lt2⟩ = B i j :=
    kroneckerReindex_one_entry_eq B i j ⟨0, ht⟩ ⟨I, hI_lt2⟩ ⟨J, hJ_lt2⟩
      (by simp [hI_def]) (by simp [hJ_def])
  rw [← hB_rhs, ← hB_val]
  by_cases huv : u = v
  · subst huv
    rw [kroneckerReindex_one_entry_eq C a b u ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hi_val hj_val]
    dsimp [C, Matrix.of_apply]
    have hI0_lt2 : a.1 * s * t < s * m₀ * t :=
      Nat.mul_lt_mul_of_pos_right (mul_comm m₀ s ▸ mul_add_lt_mul a.2 hs) ht
    have hJ0_lt2 : b.1 * s * t < s * n₀ * t :=
      Nat.mul_lt_mul_of_pos_right (mul_comm n₀ s ▸ mul_add_lt_mul b.2 hs) ht
    have hI0_lt1 : a.1 * s * t < m * s := hrow ▸ hI0_lt2
    have hJ0_lt1 : b.1 * s * t < n * s := hcol ▸ hJ0_lt2
    have hB0 := hentry (a.1 * s * t) (b.1 * s * t) hI0_lt1 hJ0_lt1 hI0_lt2 hJ0_lt2
    have hB0_rhs : kroneckerReindex B (1 : Matrix (Fin t) (Fin t) R)
        ⟨a.1 * s * t, hI0_lt2⟩ ⟨b.1 * s * t, hJ0_lt2⟩ =
        B ⟨a.1 * s, mul_comm m₀ s ▸ mul_add_lt_mul a.2 hs⟩
          ⟨b.1 * s, mul_comm n₀ s ▸ mul_add_lt_mul b.2 hs⟩ :=
      kroneckerReindex_one_entry_eq B _ _ ⟨0, ht⟩ ⟨a.1 * s * t, hI0_lt2⟩ ⟨b.1 * s * t, hJ0_lt2⟩
        (by simp) (by simp)
    have hA0_lhs : kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R)
        ⟨a.1 * s * t, hI0_lt1⟩ ⟨b.1 * s * t, hJ0_lt1⟩ =
        A ⟨a.1 * t, hm_eq ▸ mul_add_lt_mul a.2 ht⟩
          ⟨b.1 * t, hn_eq ▸ mul_add_lt_mul b.2 ht⟩ :=
      kroneckerReindex_one_entry_eq A _ _ ⟨0, hs⟩ ⟨a.1 * s * t, hI0_lt1⟩ ⟨b.1 * s * t, hJ0_lt1⟩
        (by simp only; ring) (by simp only; ring)
    rw [← hB0_rhs, ← hB0, hA0_lhs]
    have hq_lt : (u.1 * t) / s < t :=
      (Nat.div_lt_iff_lt_mul hs).mpr (mul_comm s t ▸ Nat.mul_lt_mul_of_pos_right u.2 ht)
    have hAu : kroneckerReindex A (1 : Matrix (Fin s) (Fin s) R) ⟨I, hI_lt1⟩ ⟨J, hJ_lt1⟩ =
        A ⟨a.1 * t + (u.1 * t) / s, hm_eq ▸ mul_add_lt_mul a.2 hq_lt⟩
          ⟨b.1 * t + (u.1 * t) / s, hn_eq ▸ mul_add_lt_mul b.2 hq_lt⟩ := by
      have hdecomp : I = (a.1 * t + (u.1 * t) / s) * s + (u.1 * t) % s := by
        have hd := Nat.div_add_mod (u.1 * t) s
        rw [hI_def, hi_val]; linarith
      have hdecomp_b : J = (b.1 * t + (u.1 * t) / s) * s + (u.1 * t) % s := by
        have hd := Nat.div_add_mod (u.1 * t) s
        rw [hJ_def, hj_val]; linarith
      exact kroneckerReindex_one_entry_eq A _ _ ⟨(u.1 * t) % s, Nat.mod_lt _ hs⟩
        ⟨I, hI_lt1⟩ ⟨J, hJ_lt1⟩ hdecomp hdecomp_b
    exact hAu.trans
      (coprime_left_const hs ht hcop hm_eq hn_eq rfl rfl A B hentry a b ((u.1 * t) / s) hq_lt)
  · have hC_zero : kroneckerReindex C (1 : Matrix (Fin s) (Fin s) R)
        ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ = 0 := by
      apply kroneckerReindex_one_eq_zero_of_mod_ne
      simp [hi_val, hj_val, Nat.mod_eq_of_lt u.2, Nat.mod_eq_of_lt v.2, Fin.val_eq_val, huv]
    rw [hC_zero]
    refine kroneckerReindex_one_eq_zero_of_mod_ne A ⟨I, hI_lt1⟩ ⟨J, hJ_lt1⟩ ?_
    simp only [hI_def, hJ_def, hi_val, hj_val]
    intro hmod
    have hmod' : (u.1 * t) % s = (v.1 * t) % s := by
      have h1 : ((a.1 * s + u.1) * t) % s = (u.1 * t) % s := by
        have : (a.1 * s + u.1) * t = s * (a.1 * t) + u.1 * t := by ring
        rw [this, Nat.mul_add_mod_self_left]
      have h2 : ((b.1 * s + v.1) * t) % s = (v.1 * t) % s := by
        have : (b.1 * s + v.1) * t = s * (b.1 * t) + v.1 * t := by ring
        rw [this, Nat.mul_add_mod_self_left]
      rwa [h1, h2] at hmod
    apply huv
    ext
    suffices hle : ∀ x y : ℕ, x < s → y < s → x ≤ y → (x * t) % s = (y * t) % s → x = y by
      rcases le_total u.1 v.1 with h | h
      · exact hle u.1 v.1 u.2 v.2 h hmod'
      · exact (hle v.1 u.1 v.2 u.2 h hmod'.symm).symm
    intro x y hx hy hxy hm
    have hdvd : s ∣ (y - x) * t := by
      refine ⟨y * t / s - x * t / s, ?_⟩
      have h1 := Nat.div_add_mod (x * t) s
      have h2 := Nat.div_add_mod (y * t) s
      have h3 : x * t ≤ y * t := Nat.mul_le_mul_right t hxy
      rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
      omega
    have hdvd2 : s ∣ y - x := hcop.dvd_of_dvd_mul_right hdvd
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
    omega

end CoprimeFactorization

end Papers.arxiv_1608_01578
