module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_1608_01578.BasisSpan

/-!
# Linear Independence and Countable Basis for `(Σ_μ, ∔)`

This module completes the proof of Theorem 15 of Kuize Zhang,
"Basis for the linear space of matrices under equivalence" (`arXiv:1608.01578v1`),
establishing linear independence of `𝓓_μ ∪ 𝓝_μ` and constructing the resulting countable
infinite `ℝ`-basis of `(Σ_μ, ∔)`.

## Main declarations

* `Papers.arxiv_1608_01578.coprime_basis_triple_eq`: if `gcd(i₁, J₁, J₂) = 1 = gcd(i₂, J₁', J₂')`,
  `i₁ ∣ t`, `i₂ ∣ t`, `J₁ * (t / i₁) = J₁' * (t / i₂)`, and `J₂ * (t / i₁) = J₂' * (t / i₂)`, then
  `(i₁, J₁, J₂) = (i₂, J₁', J₂')` (Equations (29)–(31)).
* `Papers.arxiv_1608_01578.linearIndependent_basisElem`: the countable family `𝓓_μ ∪ 𝓝_μ`
  (`basisElem`) is `ℝ`-linearly independent in `(Σ_μ, ∔)`.
* `Papers.arxiv_1608_01578.quotientSigmaBasis`: the resulting countable infinite
  `Module.Basis (BasisIndex p q) ℝ (QuotientSigma μ)` (Theorem 15).
* `Papers.arxiv_1608_01578.DiagBasisIndex`, `Papers.arxiv_1608_01578.OffDiagBasisIndex`,
  `Papers.arxiv_1608_01578.basisIndexSumEquiv`: partition of `BasisIndex p q` into diagonal
  `𝓓_μ` (Equation (18)) and off-diagonal `𝓝_μ` (Equation (19)).
* `Papers.arxiv_1608_01578.countable_basisIndex`, `Papers.arxiv_1608_01578.infinite_basisIndex`:
  proof that `𝓓_μ ∪ 𝓝_μ` is countably infinite.

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 2
(Theorem 15, Equations (18)–(19) and (26)–(31)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section BasisIndependence

/-- Coprime ratio uniqueness (Equations (29)–(31)): if `0 < i₁, i₂, t`, `i₁ ∣ t`,
`i₂ ∣ t`, `gcd(i₁, J₁, J₂) = 1 = gcd(i₂, J₁', J₂')`, `J₁ * (t / i₁) = J₁' * (t / i₂)`, and
`J₂ * (t / i₁) = J₂' * (t / i₂)`, then `i₁ = i₂`, `J₁ = J₁'`, and `J₂ = J₂'`. -/
theorem coprime_basis_triple_eq {i₁ i₂ J₁ J₂ J₁' J₂' t : ℕ}
    (hi₁ : 0 < i₁) (hi₂ : 0 < i₂) (ht : 0 < t)
    (hdvd₁ : i₁ ∣ t) (hdvd₂ : i₂ ∣ t)
    (hcop₁ : Nat.gcd i₁ (Nat.gcd J₁ J₂) = 1)
    (hcop₂ : Nat.gcd i₂ (Nat.gcd J₁' J₂') = 1)
    (h1 : J₁ * (t / i₁) = J₁' * (t / i₂))
    (h2 : J₂ * (t / i₁) = J₂' * (t / i₂)) :
    i₁ = i₂ ∧ J₁ = J₁' ∧ J₂ = J₂' := by
  have ht₁ : (t / i₁) * i₁ = t := Nat.div_mul_cancel hdvd₁
  have ht₂ : (t / i₂) * i₂ = t := Nat.div_mul_cancel hdvd₂
  have hcross1 : (J₁ * i₂) * t = (J₁' * i₁) * t := by
    calc
      (J₁ * i₂) * t = (J₁ * ((t / i₁) * i₁)) * i₂ := by rw [ht₁]; ring
      _ = (J₁ * (t / i₁)) * (i₁ * i₂) := by ring
      _ = (J₁' * (t / i₂)) * (i₁ * i₂) := by rw [h1]
      _ = (J₁' * ((t / i₂) * i₂)) * i₁ := by ring
      _ = (J₁' * i₁) * t := by rw [ht₂]; ring
  have hcross2 : (J₂ * i₂) * t = (J₂' * i₁) * t := by
    calc
      (J₂ * i₂) * t = (J₂ * ((t / i₁) * i₁)) * i₂ := by rw [ht₁]; ring
      _ = (J₂ * (t / i₁)) * (i₁ * i₂) := by ring
      _ = (J₂' * (t / i₂)) * (i₁ * i₂) := by rw [h2]
      _ = (J₂' * ((t / i₂) * i₂)) * i₁ := by ring
      _ = (J₂' * i₁) * t := by rw [ht₂]; ring
  have hJ1 : J₁ * i₂ = J₁' * i₁ := Nat.eq_of_mul_eq_mul_right ht hcross1
  have hJ2 : J₂ * i₂ = J₂' * i₁ := Nat.eq_of_mul_eq_mul_right ht hcross2
  set g := Nat.gcd i₁ i₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hi₁
  have hg1 : g ∣ i₁ := Nat.gcd_dvd_left i₁ i₂
  have hg2 : g ∣ i₂ := Nat.gcd_dvd_right i₁ i₂
  set a := i₁ / g
  set b := i₂ / g
  have ha_eq : g * a = i₁ := Nat.mul_div_cancel' hg1
  have hb_eq : g * b = i₂ := Nat.mul_div_cancel' hg2
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hJ1_ab : J₁ * b = J₁' * a := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (J₁ * b) = J₁ * (g * b) := by ring
      _ = J₁ * i₂ := by rw [hb_eq]
      _ = J₁' * i₁ := hJ1
      _ = J₁' * (g * a) := by rw [ha_eq]
      _ = g * (J₁' * a) := by ring
  have hJ2_ab : J₂ * b = J₂' * a := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (J₂ * b) = J₂ * (g * b) := by ring
      _ = J₂ * i₂ := by rw [hb_eq]
      _ = J₂' * i₁ := hJ2
      _ = J₂' * (g * a) := by rw [ha_eq]
      _ = g * (J₂' * a) := by ring
  have ha_dvd_J1 : a ∣ J₁ := hcop_ab.dvd_of_dvd_mul_right ⟨J₁', hJ1_ab.trans (mul_comm J₁' a)⟩
  have ha_dvd_J2 : a ∣ J₂ := hcop_ab.dvd_of_dvd_mul_right ⟨J₂', hJ2_ab.trans (mul_comm J₂' a)⟩
  have ha_dvd_i1 : a ∣ i₁ := ⟨g, ha_eq.symm.trans (mul_comm g a)⟩
  have ha_dvd_1 : a ∣ 1 := by
    rw [← hcop₁]
    exact Nat.dvd_gcd ha_dvd_i1 (Nat.dvd_gcd ha_dvd_J1 ha_dvd_J2)
  have ha1 : a = 1 := Nat.dvd_one.mp ha_dvd_1
  have hb_dvd_J1' : b ∣ J₁' :=
    hcop_ab.symm.dvd_of_dvd_mul_right ⟨J₁, hJ1_ab.symm.trans (mul_comm J₁ b)⟩
  have hb_dvd_J2' : b ∣ J₂' :=
    hcop_ab.symm.dvd_of_dvd_mul_right ⟨J₂, hJ2_ab.symm.trans (mul_comm J₂ b)⟩
  have hb_dvd_i2 : b ∣ i₂ := ⟨g, hb_eq.symm.trans (mul_comm g b)⟩
  have hb_dvd_1 : b ∣ 1 := by
    rw [← hcop₂]
    exact Nat.dvd_gcd hb_dvd_i2 (Nat.dvd_gcd hb_dvd_J1' hb_dvd_J2')
  have hb1 : b = 1 := Nat.dvd_one.mp hb_dvd_1
  have hi_eq : i₁ = i₂ := by rw [← ha_eq, ← hb_eq, ha1, hb1]
  subst hi_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hi₁ hJ1, Nat.eq_of_mul_eq_mul_right hi₁ hJ2⟩

/-- Lifted basis matrix `(E^{p × q}_{kl} ⊗ E^{i × i}_{j₁ j₂}) ⊗ I_{t / i}` reindexed to
`(t * p) × (t * q)` when `i ∣ t`. -/
private def liftedBasisMat {μ : ℚ} {p q i t : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k : Fin p) (l : Fin q) (hi : 0 < i)
    (j₁ j₂ : Fin i) (hdvd : i ∣ t) : Matrix (Fin (t * p)) (Fin (t * q)) ℝ :=
  have hs_mul : i * (t / i) = t := Nat.mul_div_cancel' hdvd
  have hrows : (basisRatioMat hp hq hrat k l hi j₁ j₂).rows * (t / i) = t * p := by
    rw [basisRatioMat_rows]
    calc
      (p * i) * (t / i) = p * (i * (t / i)) := by ring
      _ = p * t := by rw [hs_mul]
      _ = t * p := by ring
  have hcols : (basisRatioMat hp hq hrat k l hi j₁ j₂).cols * (t / i) = t * q := by
    rw [basisRatioMat_cols]
    calc
      (q * i) * (t / i) = q * (i * (t / i)) := by ring
      _ = q * t := by rw [hs_mul]
      _ = t * q := by ring
  (kroneckerReindex (basisRatioMat hp hq hrat k l hi j₁ j₂).val
    (1 : Matrix (Fin (t / i)) (Fin (t / i)) ℝ)).submatrix
    (Fin.cast hrows.symm) (Fin.cast hcols.symm)

private lemma posMatrix_ext {A B : PosMatrix} (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hv : ∀ (i : Fin A.rows) (j : Fin A.cols),
      A.val i j = B.val (Fin.cast hr i) (Fin.cast hc j)) :
    A = B := by
  rcases A with ⟨rA, cA, hrA, hcA, vA⟩
  rcases B with ⟨rB, cB, hrB, hcB, vB⟩
  dsimp at hr hc hv
  subst hr hc
  congr 1
  ext i j
  exact hv i j

private lemma mk_basisElem_eq_liftedBasisMat {μ : ℚ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (u : BasisIndex p q) {t : ℕ} (ht : 0 < t)
    (hdvd : u.1.2.2.1.1 ∣ t) (hrT : ((t * p : ℕ) : ℚ) / ((t * q : ℕ) : ℚ) = μ) :
    basisElem hp hq hrat u =
      QuotientSigma.mk ⟨t * p, t * q, Nat.mul_pos ht hp, Nat.mul_pos ht hq, hrT,
        liftedBasisMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2 u.1.2.2.2.1 u.1.2.2.2.2 hdvd⟩ := by
  have hs_pos : 0 < t / u.1.2.2.1.1 :=
    Nat.div_pos (Nat.le_of_dvd ht hdvd) u.1.2.2.1.2
  have hs_mul : u.1.2.2.1.1 * (t / u.1.2.2.1.1) = t := Nat.mul_div_cancel' hdvd
  apply Quotient.sound
  refine ⟨t / u.1.2.2.1.1, 1, hs_pos, zero_lt_one, ?_⟩
  have hrows : ((basisRatioMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
        u.1.2.2.2.1 u.1.2.2.2.2).toPosMatrix.kronOne hs_pos).rows =
      (({ rows := t * p, cols := t * q, rows_pos := Nat.mul_pos ht hp,
          cols_pos := Nat.mul_pos ht hq, ratio_eq := hrT,
          val := liftedBasisMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
            u.1.2.2.2.1 u.1.2.2.2.2
            hdvd } : RatioMatrix μ).toPosMatrix.kronOne zero_lt_one).rows := by
    simp only [RatioMatrix.toPosMatrix_rows, PosMatrix.kronOne_rows, basisRatioMat_rows]
    calc
      p * u.1.2.2.1.1 * (t / u.1.2.2.1.1) = p * (u.1.2.2.1.1 * (t / u.1.2.2.1.1)) := by ring
      _ = p * t := by rw [hs_mul]
      _ = t * p * 1 := by ring
  have hcols : ((basisRatioMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
        u.1.2.2.2.1 u.1.2.2.2.2).toPosMatrix.kronOne hs_pos).cols =
      (({ rows := t * p, cols := t * q, rows_pos := Nat.mul_pos ht hp,
          cols_pos := Nat.mul_pos ht hq, ratio_eq := hrT,
          val := liftedBasisMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
            u.1.2.2.2.1 u.1.2.2.2.2
            hdvd } : RatioMatrix μ).toPosMatrix.kronOne zero_lt_one).cols := by
    simp only [RatioMatrix.toPosMatrix_cols, PosMatrix.kronOne_cols, basisRatioMat_cols]
    calc
      q * u.1.2.2.1.1 * (t / u.1.2.2.1.1) = q * (u.1.2.2.1.1 * (t / u.1.2.2.1.1)) := by ring
      _ = q * t := by rw [hs_mul]
      _ = t * q * 1 := by ring
  refine posMatrix_ext hrows hcols fun a b ↦ ?_
  · have hr_inner : t * p = p * u.1.2.2.1.1 * (t / u.1.2.2.1.1) := by
      calc
        t * p = p * t := by ring
        _ = p * (u.1.2.2.1.1 * (t / u.1.2.2.1.1)) := by rw [hs_mul]
        _ = p * u.1.2.2.1.1 * (t / u.1.2.2.1.1) := by ring
    have hc_inner : t * q = q * u.1.2.2.1.1 * (t / u.1.2.2.1.1) := by
      calc
        t * q = q * t := by ring
        _ = q * (u.1.2.2.1.1 * (t / u.1.2.2.1.1)) := by rw [hs_mul]
        _ = q * u.1.2.2.1.1 * (t / u.1.2.2.1.1) := by ring
    have hlhs_rfl : ((basisRatioMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
        u.1.2.2.2.1 u.1.2.2.2.2).toPosMatrix.kronOne hs_pos).val a b =
      kroneckerReindex (Matrix.single u.1.1 u.1.2.1 (1 : ℝ))
        (Matrix.single u.1.2.2.2.1 u.1.2.2.2.2 (1 : ℝ))
        (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      (1 : Matrix (Fin (t / u.1.2.2.1.1)) (Fin (t / u.1.2.2.1.1)) ℝ)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := by
      simp only [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val, basisRatioMat_val]
      erw [kroneckerReindex_apply]
      rfl
    have hrhs_rfl : ((RatioMatrix.mk (t * p) (t * q)
        (Nat.mul_pos ht hp) (Nat.mul_pos ht hq) hrT
        (liftedBasisMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2
          u.1.2.2.2.1 u.1.2.2.2.2 hdvd)).toPosMatrix.kronOne zero_lt_one).val
        (Fin.cast hrows a) (Fin.cast hcols b) =
      (kroneckerReindex (Matrix.single u.1.1 u.1.2.1 (1 : ℝ))
          (Matrix.single u.1.2.2.2.1 u.1.2.2.2.2 (1 : ℝ))
          (finProdFinEquiv.symm
            (Fin.cast hr_inner (finProdFinEquiv.symm (Fin.cast hrows a)).1)).1
          (finProdFinEquiv.symm
            (Fin.cast hc_inner (finProdFinEquiv.symm (Fin.cast hcols b)).1)).1 *
        (1 : Matrix (Fin (t / u.1.2.2.1.1)) (Fin (t / u.1.2.2.1.1)) ℝ)
          (finProdFinEquiv.symm
            (Fin.cast hr_inner (finProdFinEquiv.symm (Fin.cast hrows a)).1)).2
          (finProdFinEquiv.symm
            (Fin.cast hc_inner (finProdFinEquiv.symm (Fin.cast hcols b)).1)).2) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (finProdFinEquiv.symm (Fin.cast hrows a)).2
        (finProdFinEquiv.symm (Fin.cast hcols b)).2 := by
      simp only [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val]
      erw [kroneckerReindex_apply]
      simp only [liftedBasisMat, basisRatioMat_val]
      erw [Matrix.submatrix_apply, kroneckerReindex_apply]
      rfl
    rw [hlhs_rfl, hrhs_rfl]
    have hone1 : ∀ x y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) x y = 1 := fun x y ↦ by
      rw [Subsingleton.elim x y, Matrix.one_apply_eq]
    simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, hone1, mul_one,
      Nat.div_one, Matrix.one_apply, Fin.ext_iff]
    rfl

/-- Pointwise evaluation of `liftedBasisMat` at `(k₀ * t + remR, l₀ * t + remC)` where
`remR, remC < t`. -/
private lemma liftedBasisMat_entry_eq {μ : ℚ} {p q i t : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) (k k₀ : Fin p) (l l₀ : Fin q) (hi : 0 < i) (ht : 0 < t)
    (j₁ j₂ : Fin i) (hdvd : i ∣ t) (remR remC : ℕ) (hremR : remR < t) (hremC : remC < t)
    (hR : k₀.1 * t + remR < t * p) (hC : l₀.1 * t + remC < t * q) :
    liftedBasisMat hp hq hrat k l hi j₁ j₂ hdvd ⟨k₀.1 * t + remR, hR⟩ ⟨l₀.1 * t + remC, hC⟩ =
      (if k = k₀ ∧ l = l₀ then (1 : ℝ) else 0) *
      (if remR / (t / i) = j₁.1 ∧ remC / (t / i) = j₂.1 then 1 else 0) *
      (if remR % (t / i) = remC % (t / i) then 1 else 0) := by
  let s := t / i
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd ht hdvd) hi
  have hs_mul : i * s = t := Nat.mul_div_cancel' hdvd
  have hremR_lt_s : remR / s < i :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, hs_mul]; exact hremR)
  have hremC_lt_s : remC / s < i :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, hs_mul]; exact hremC)
  have hR_div_s : (k₀.1 * t + remR) / s = k₀.1 * i + remR / s := by
    have h1 : k₀.1 * t + remR = s * (k₀.1 * i) + remR := by rw [← hs_mul]; ring
    rw [h1, Nat.mul_add_div hs]
  have hC_div_s : (l₀.1 * t + remC) / s = l₀.1 * i + remC / s := by
    have h1 : l₀.1 * t + remC = s * (l₀.1 * i) + remC := by rw [← hs_mul]; ring
    rw [h1, Nat.mul_add_div hs]
  have hR_div_si : (k₀.1 * t + remR) / s / i = k₀.1 := by
    rw [hR_div_s, mul_comm k₀.1 i, Nat.mul_add_div hi, Nat.div_eq_of_lt hremR_lt_s, add_zero]
  have hC_div_si : (l₀.1 * t + remC) / s / i = l₀.1 := by
    rw [hC_div_s, mul_comm l₀.1 i, Nat.mul_add_div hi, Nat.div_eq_of_lt hremC_lt_s, add_zero]
  have hR_rem_si : (k₀.1 * t + remR) / s % i = remR / s := by
    rw [hR_div_s, mul_comm k₀.1 i, Nat.mul_add_mod, Nat.mod_eq_of_lt hremR_lt_s]
  have hC_rem_si : (l₀.1 * t + remC) / s % i = remC / s := by
    rw [hC_div_s, mul_comm l₀.1 i, Nat.mul_add_mod, Nat.mod_eq_of_lt hremC_lt_s]
  have hR_mod_s : (k₀.1 * t + remR) % s = remR % s := by
    have h1 : k₀.1 * t + remR = s * (k₀.1 * i) + remR := by rw [← hs_mul]; ring
    rw [h1, Nat.mul_add_mod]
  have hC_mod_s : (l₀.1 * t + remC) % s = remC % s := by
    have h1 : l₀.1 * t + remC = s * (l₀.1 * i) + remC := by rw [← hs_mul]; ring
    rw [h1, Nat.mul_add_mod]
  have h0 : liftedBasisMat hp hq hrat k l hi j₁ j₂ hdvd
      ⟨k₀.1 * t + remR, hR⟩ ⟨l₀.1 * t + remC, hC⟩ =
    ((if k.1 = (k₀.1 * t + remR) / (t / i) / i ∧
          l.1 = (l₀.1 * t + remC) / (t / i) / i
        then (1 : ℝ) else 0) *
      if j₁.1 = (k₀.1 * t + remR) / (t / i) % i ∧
          j₂.1 = (l₀.1 * t + remC) / (t / i) % i
        then 1 else 0) *
    (if (k₀.1 * t + remR) % (t / i) = (l₀.1 * t + remC) % (t / i) then 1 else 0) := by
    dsimp [liftedBasisMat, basisRatioMat_val, Matrix.submatrix_apply]
    simp only [kroneckerReindex_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.ext_iff, Fin.divNat, Fin.modNat]
    rfl
  rw [h0]
  change ((if k.1 = (k₀.1 * t + remR) / s / i ∧ l.1 = (l₀.1 * t + remC) / s / i
        then (1 : ℝ) else 0) *
      if j₁.1 = (k₀.1 * t + remR) / s % i ∧ j₂.1 = (l₀.1 * t + remC) / s % i then 1 else 0) *
    (if (k₀.1 * t + remR) % s = (l₀.1 * t + remC) % s then 1 else 0) =
    (if k = k₀ ∧ l = l₀ then (1 : ℝ) else 0) *
    (if remR / s = j₁.1 ∧ remC / s = j₂.1 then 1 else 0) *
    (if remR % s = remC % s then 1 else 0)
  rw [hR_div_si, hC_div_si, hR_rem_si, hC_rem_si, hR_mod_s, hC_mod_s]
  simp only [Fin.ext_iff, eq_comm (a := k.1), eq_comm (a := l.1),
    eq_comm (a := j₁.1), eq_comm (a := j₂.1)]

section WithPosRatioBasis

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaBasis {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaBasis {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- **Theorem 15 part (ii) (linear independence)**: the countable family
`𝓓_μ ∪ 𝓝_μ` (`basisElem`) is `ℝ`-linearly independent in `(Σ_μ, ∔)`. -/
theorem linearIndependent_basisElem {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrat : (p : ℚ) / (q : ℚ) = μ) :
    LinearIndependent ℝ (basisElem hp hq hrat) := by
  classical
  rw [linearIndependent_iff']
  intro S g hsum
  by_contra hnot
  push Not at hnot
  let S' : Finset (BasisIndex p q) := S.filter (fun u ↦ g u ≠ 0)
  have hS'_ne : S'.Nonempty := by
    obtain ⟨u, huS, hgu⟩ := hnot
    exact ⟨u, Finset.mem_filter.mpr ⟨huS, hgu⟩⟩
  have hsum_S' : ∑ u ∈ S', g u • basisElem hp hq hrat u = 0 := by
    have hfilt : ∑ u ∈ S.filter (fun u ↦ g u ≠ 0), g u • basisElem hp hq hrat u =
        ∑ u ∈ S, g u • basisElem hp hq hrat u := by
      refine Finset.sum_filter_of_ne fun u _ hne ↦ ?_
      intro h0
      apply hne
      rw [h0, zero_smul]
    exact hfilt.trans hsum
  have ht_exists : ∃ t : ℕ, 0 < t ∧ ∀ u ∈ S', u.1.2.2.1.1 ∣ t := by
    refine ⟨S'.lcm (fun u ↦ u.1.2.2.1.1), ?_, fun u hu ↦ Finset.dvd_lcm hu⟩
    induction S' using Finset.induction_on with
    | empty => simp
    | @insert a U _ ih =>
      rw [Finset.lcm_insert]
      exact Nat.lcm_pos a.1.2.2.1.2 ih
  obtain ⟨t, ht_pos, ht_dvd⟩ := ht_exists
  have hrT : ((t * p : ℕ) : ℚ) / ((t * q : ℕ) : ℚ) = μ := by
    have ht' : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht_pos)
    push_cast; rw [mul_div_mul_left _ _ ht', hrat]
  let score : BasisIndex p q → ℕ := fun u ↦ (u.1.2.2.2.1.1 + 1) * (t / u.1.2.2.1.1)
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image S' score hS'_ne
  let k₀ : Fin p := u₀.1.1
  let l₀ : Fin q := u₀.1.2.1
  let i₀ : ℕ := u₀.1.2.2.1.1
  let hi₀ : 0 < i₀ := u₀.1.2.2.1.2
  let j₁₀ : Fin i₀ := u₀.1.2.2.2.1
  let j₂₀ : Fin i₀ := u₀.1.2.2.2.2
  have hi₀_dvd : i₀ ∣ t := ht_dvd u₀ hu₀_mem
  let s₀ : ℕ := t / i₀
  have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd ht_pos hi₀_dvd) hi₀
  have hs₀_mul : i₀ * s₀ = t := Nat.mul_div_cancel' hi₀_dvd
  let remR : ℕ := j₁₀.1 * s₀ + (s₀ - 1)
  let remC : ℕ := j₂₀.1 * s₀ + (s₀ - 1)
  have hremR_lt : remR < t := by
    have h1 : (j₁₀.1 + 1) * s₀ ≤ i₀ * s₀ := Nat.mul_le_mul_right s₀ j₁₀.2
    have h2 : j₁₀.1 * s₀ + (s₀ - 1) < (j₁₀.1 + 1) * s₀ := by
      rw [Nat.add_mul, one_mul]; omega
    omega
  have hremC_lt : remC < t := by
    have h1 : (j₂₀.1 + 1) * s₀ ≤ i₀ * s₀ := Nat.mul_le_mul_right s₀ j₂₀.2
    have h2 : j₂₀.1 * s₀ + (s₀ - 1) < (j₂₀.1 + 1) * s₀ := by
      rw [Nat.add_mul, one_mul]; omega
    omega
  let R : ℕ := k₀.1 * t + remR
  let C : ℕ := l₀.1 * t + remC
  have hR_lt : R < t * p := by
    have h1 : (k₀.1 + 1) * t ≤ p * t := Nat.mul_le_mul_right t k₀.2
    rw [mul_comm p t, Nat.add_mul, one_mul] at h1
    omega
  have hC_lt : C < t * q := by
    have h1 : (l₀.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t l₀.2
    rw [mul_comm q t, Nat.add_mul, one_mul] at h1
    omega
  let M_of : (u : BasisIndex p q) → u ∈ S' → Matrix (Fin (t * p)) (Fin (t * q)) ℝ := fun u hu ↦
    liftedBasisMat hp hq hrat u.1.1 u.1.2.1 u.1.2.2.1.2 u.1.2.2.2.1 u.1.2.2.2.2 (ht_dvd u hu)
  have hM_u₀ : M_of u₀ hu₀_mem ⟨R, hR_lt⟩ ⟨C, hC_lt⟩ = 1 := by
    dsimp [M_of]
    rw [liftedBasisMat_entry_eq hp hq hrat k₀ k₀ l₀ l₀ hi₀ ht_pos j₁₀ j₂₀ hi₀_dvd remR remC
      hremR_lt hremC_lt hR_lt hC_lt]
    have hdivR : remR / s₀ = j₁₀.1 := by
      dsimp [remR]
      rw [mul_comm j₁₀.1 s₀, Nat.mul_add_div hs₀_pos, Nat.div_eq_of_lt (by omega : s₀ - 1 < s₀),
        add_zero]
    have hdivC : remC / s₀ = j₂₀.1 := by
      dsimp [remC]
      rw [mul_comm j₂₀.1 s₀, Nat.mul_add_div hs₀_pos, Nat.div_eq_of_lt (by omega : s₀ - 1 < s₀),
        add_zero]
    have hmodR : remR % s₀ = s₀ - 1 := by
      dsimp [remR]
      rw [mul_comm j₁₀.1 s₀, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s₀ - 1 < s₀)]
    have hmodC : remC % s₀ = s₀ - 1 := by
      dsimp [remC]
      rw [mul_comm j₂₀.1 s₀, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s₀ - 1 < s₀)]
    change (((if k₀ = k₀ ∧ l₀ = l₀ then (1 : ℝ) else 0) *
          if remR / s₀ = j₁₀.1 ∧ remC / s₀ = j₂₀.1 then 1 else 0) *
        if remR % s₀ = remC % s₀ then 1 else 0) = 1
    rw [hdivR, hdivC, hmodR, hmodC]
    simp
  have hM_other : ∀ (u : BasisIndex p q) (hu : u ∈ S'), u ≠ u₀ →
      M_of u hu ⟨R, hR_lt⟩ ⟨C, hC_lt⟩ = 0 := by
    intro u hu hne
    by_contra hnz
    dsimp [M_of] at hnz
    rw [liftedBasisMat_entry_eq hp hq hrat u.1.1 k₀ u.1.2.1 l₀ u.1.2.2.1.2 ht_pos
      u.1.2.2.2.1 u.1.2.2.2.2 (ht_dvd u hu) remR remC hremR_lt hremC_lt hR_lt hC_lt] at hnz
    split_ifs at hnz with hkl hq12 hmod
    · rcases hkl with ⟨hk_eq, hl_eq⟩
      rcases hq12 with ⟨hq1, hq2⟩
      set s := t / u.1.2.2.1.1
      have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd ht_pos (ht_dvd u hu)) u.1.2.2.1.2
      have hremR_lt_mul : remR < (u.1.2.2.2.1.1 + 1) * s := by
        have h1 := Nat.lt_mul_of_div_lt (by omega : remR / s < u.1.2.2.2.1.1 + 1) hs_pos
        linarith [h1]
      have hremR_eq : remR = (j₁₀.1 + 1) * s₀ - 1 := by
        dsimp [remR]; rw [Nat.add_mul, one_mul]; omega
      have hscore_le1 : (j₁₀.1 + 1) * s₀ ≤ (u.1.2.2.2.1.1 + 1) * s := by
        have h1 : (j₁₀.1 + 1) * s₀ = remR + 1 := by
          dsimp [remR]; rw [Nat.add_mul, one_mul]; omega
        omega
      have hscore_le2 : (u.1.2.2.2.1.1 + 1) * s ≤ (j₁₀.1 + 1) * s₀ := hu₀_max u hu
      have hscore_eq : (u.1.2.2.2.1.1 + 1) * s = (j₁₀.1 + 1) * s₀ :=
        le_antisymm hscore_le2 hscore_le1
      have hremR_s : remR = u.1.2.2.2.1.1 * s + (s - 1) := by
        rw [hremR_eq, ← hscore_eq, Nat.add_mul, one_mul]; omega
      have hmodR_s : remR % s = s - 1 := by
        rw [hremR_s, mul_comm u.1.2.2.2.1.1 s, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : s - 1 < s)]
      have hmodC_s : remC % s = s - 1 := hmod.symm.trans hmodR_s
      have hremC_s : remC = (u.1.2.2.2.2.1 + 1) * s - 1 := by
        have hdecomp : s * (remC / s) + remC % s = remC := Nat.div_add_mod remC s
        rw [hq2, hmodC_s] at hdecomp
        have hmul : (u.1.2.2.2.2.1 + 1) * s = s * u.1.2.2.2.2.1 + s := by ring
        omega
      have hremC_eq : remC = (j₂₀.1 + 1) * s₀ - 1 := by
        dsimp [remC]; rw [Nat.add_mul, one_mul]; omega
      have hscoreC_eq : (u.1.2.2.2.2.1 + 1) * s = (j₂₀.1 + 1) * s₀ := by
        have hpos1 : 0 < (u.1.2.2.2.2.1 + 1) * s := Nat.mul_pos (Nat.succ_pos _) hs_pos
        have hpos2 : 0 < (j₂₀.1 + 1) * s₀ := Nat.mul_pos (Nat.succ_pos _) hs₀_pos
        omega
      have htriple := coprime_basis_triple_eq u.1.2.2.1.2 hi₀ ht_pos (ht_dvd u hu) hi₀_dvd
        u.2 u₀.2 hscore_eq hscoreC_eq
      rcases htriple with ⟨hi_eq, hj1_eq, hj2_eq⟩
      apply hne
      apply Subtype.ext
      rcases u with ⟨⟨uk, ul, ⟨ui, uhi⟩, ⟨uj1, huj1⟩, ⟨uj2, huj2⟩⟩, ucop⟩
      rcases u₀ with ⟨⟨uk0, ul0, ⟨ui0, uhi0⟩, ⟨uj10, huj10⟩, ⟨uj20, huj20⟩⟩, ucop0⟩
      dsimp [k₀, l₀, i₀, j₁₀, j₂₀] at hk_eq hl_eq hi_eq hj1_eq hj2_eq
      subst hk_eq hl_eq hi_eq
      have hj1' : uj1 = uj10 := Nat.succ.inj hj1_eq
      have hj2' : uj2 = uj20 := Nat.succ.inj hj2_eq
      subst hj1' hj2'
      rfl
    all_goals simp at hnz
  have hsum_lift : ∑ u ∈ S', g u • basisElem hp hq hrat u =
      QuotientSigma.mk ⟨t * p, t * q, Nat.mul_pos ht_pos hp, Nat.mul_pos ht_pos hq, hrT,
        ∑ u ∈ S'.attach, g u.1 • M_of u.1 u.2⟩ := by
    have hattach : ∑ u ∈ S', g u • basisElem hp hq hrat u =
        ∑ u ∈ S'.attach, g u.1 • basisElem hp hq hrat u.1 :=
      (Finset.sum_attach S' fun u ↦ g u • basisElem hp hq hrat u).symm
    rw [hattach]
    induction S'.attach using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)
    | @insert a U ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      conv_lhs =>
        arg 1; arg 2
        rw [mk_basisElem_eq_liftedBasisMat hp hq hrat a.1 ht_pos (ht_dvd a.1 a.2) hrT]
      change QuotientSigma.sta (QuotientSigma.smul (g a.1) _) _ = _
      rw [QuotientSigma.smul_mk]
      exact QuotientSigma.sta_mk_same_dim (Nat.mul_pos ht_pos hp) (Nat.mul_pos ht_pos hq) hrT _ _
  have hzero_mk : (0 : QuotientSigma μ) =
      QuotientSigma.mk ⟨t * p, t * q, Nat.mul_pos ht_pos hp, Nat.mul_pos ht_pos hq, hrT, 0⟩ :=
    Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv _ _ rfl rfl)
  rw [hsum_lift, hzero_mk] at hsum_S'
  rcases Quotient.exact hsum_S' with ⟨u, v, hu, hv, huv⟩
  have huv_eq : u = v :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ht_pos hp) (congr_arg PosMatrix.rows huv)
  subst huv_eq
  let idxR : Fin ((t * p) * u) := ⟨R * u, Nat.mul_lt_mul_of_pos_right hR_lt hu⟩
  let idxC : Fin ((t * q) * u) := ⟨C * u, Nat.mul_lt_mul_of_pos_right hC_lt hu⟩
  have hentry : ((RatioMatrix.mk (t * p) (t * q) (Nat.mul_pos ht_pos hp) (Nat.mul_pos ht_pos hq) hrT
      (∑ u ∈ S'.attach, g u.1 • M_of u.1 u.2)).toPosMatrix.kronOne hu).val idxR idxC =
    ((RatioMatrix.mk (t * p) (t * q) (Nat.mul_pos ht_pos hp) (Nat.mul_pos ht_pos hq) hrT
      0).toPosMatrix.kronOne hu).val idxR idxC := by
    have hsub : ∀ {X Y : PosMatrix} (h : X = Y)
        (hr : (t * p) * u = X.rows) (hc : (t * q) * u = X.cols)
        (hr' : X.rows = Y.rows) (hc' : X.cols = Y.cols)
        (i₀ : Fin ((t * p) * u)) (j₀ : Fin ((t * q) * u)),
        X.val (Fin.cast hr i₀) (Fin.cast hc j₀) =
          Y.val (Fin.cast (hr.trans hr') i₀) (Fin.cast (hc.trans hc') j₀) := by
      intro X Y h _ _ _ _ _ _; subst h; rfl
    exact hsub huv rfl rfl rfl rfl idxR idxC
  have hlhs_entry : ((RatioMatrix.mk (t * p) (t * q)
      (Nat.mul_pos ht_pos hp) (Nat.mul_pos ht_pos hq) hrT
      (∑ u ∈ S'.attach, g u.1 • M_of u.1 u.2)).toPosMatrix.kronOne hu).val idxR idxC =
    (∑ u ∈ S'.attach, g u.1 • M_of u.1 u.2)
      (finProdFinEquiv.symm idxR).1 (finProdFinEquiv.symm idxC).1 *
    (1 : Matrix (Fin u) (Fin u) ℝ)
      (finProdFinEquiv.symm idxR).2 (finProdFinEquiv.symm idxC).2 := by
    erw [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val, kroneckerReindex_apply]
    rfl
  have hrhs_entry : ((RatioMatrix.mk (t * p) (t * q)
      (Nat.mul_pos ht_pos hp) (Nat.mul_pos ht_pos hq) hrT
      0).toPosMatrix.kronOne hu).val idxR idxC =
    (0 : Matrix (Fin (t * p)) (Fin (t * q)) ℝ)
      (finProdFinEquiv.symm idxR).1 (finProdFinEquiv.symm idxC).1 *
    (1 : Matrix (Fin u) (Fin u) ℝ)
      (finProdFinEquiv.symm idxR).2 (finProdFinEquiv.symm idxC).2 := by
    erw [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val, kroneckerReindex_apply]
    rfl
  rw [hlhs_entry, hrhs_entry] at hentry
  have hr0 : (finProdFinEquiv.symm idxR).1 = ⟨R, hR_lt⟩ := by
    ext; dsimp [idxR, finProdFinEquiv]; rw [Nat.mul_div_cancel _ hu]
  have hc0 : (finProdFinEquiv.symm idxC).1 = ⟨C, hC_lt⟩ := by
    ext; dsimp [idxC, finProdFinEquiv]; rw [Nat.mul_div_cancel _ hu]
  have hr1 : (finProdFinEquiv.symm idxR).2 = ⟨0, hu⟩ := by
    ext; dsimp [idxR, finProdFinEquiv]; rw [Nat.mul_mod_left]
  have hc1 : (finProdFinEquiv.symm idxC).2 = ⟨0, hu⟩ := by
    ext; dsimp [idxC, finProdFinEquiv]; rw [Nat.mul_mod_left]
  rw [hr0, hc0, hr1, hc1] at hentry
  have hlhs_val : (∑ x ∈ S'.attach, g x.1 • M_of x.1 x.2) ⟨R, hR_lt⟩ ⟨C, hC_lt⟩ = g u₀ := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨u₀, hu₀_mem⟩]
    · rw [hM_u₀, mul_one]
    · intro x _ hne
      have hne' : x.1 ≠ u₀ := fun h ↦ hne (Subtype.ext h)
      rw [hM_other x.1 x.2 hne', mul_zero]
    · intro hnot
      exact absurd (Finset.mem_attach S' ⟨u₀, hu₀_mem⟩) hnot
  rw [hlhs_val, Matrix.zero_apply, zero_mul] at hentry
  have hgu₀_zero : g u₀ = 0 := by
    have h1 : (1 : Matrix (Fin u) (Fin u) ℝ) ⟨0, hu⟩ ⟨0, hu⟩ = 1 := Matrix.one_apply_eq _
    rw [h1, mul_one] at hentry
    exact hentry
  exact (Finset.mem_filter.mp hu₀_mem).2 hgu₀_zero

/-- **Theorem 15**: `𝓓_μ ∪ 𝓝_μ` forms a countable infinite basis of `(Σ_μ, ∔)`
over `ℝ`. -/
noncomputable def quotientSigmaBasis {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) :
    Module.Basis (BasisIndex p q) ℝ (QuotientSigma μ) :=
  Module.Basis.mk (linearIndependent_basisElem hp hq hrat)
    (le_of_eq (span_basisElem_eq_top hp hq hcop hrat).symm)

@[simp]
theorem quotientSigmaBasis_apply {μ : ℚ} [Fact (0 < μ)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hrat : (p : ℚ) / (q : ℚ) = μ) (idx : BasisIndex p q) :
    quotientSigmaBasis hp hq hcop hrat idx = basisElem hp hq hrat idx :=
  Module.Basis.mk_apply _ _ idx

end WithPosRatioBasis

section BasisPartitionAndCardinality

/-- Diagonal basis indices `𝓓_μ` (Equation (18)): elements with `j₁ = j₂` and
`gcd(i, j + 1) = 1`. -/
abbrev DiagBasisIndex (p q : ℕ) : Type :=
  {u : BasisIndex p q // u.1.2.2.2.1 = u.1.2.2.2.2}

/-- Off-diagonal basis indices `𝓝_μ` (Equation (19)): elements with `j₁ ≠ j₂` and
`gcd(i, j₁ + 1, j₂ + 1) = 1`. -/
abbrev OffDiagBasisIndex (p q : ℕ) : Type :=
  {u : BasisIndex p q // u.1.2.2.2.1 ≠ u.1.2.2.2.2}

/-- Characterization of the coprimality condition on the diagonal `j₁ = j₂`:
`gcd(i, j + 1, j + 1) = 1 ↔ gcd(i, j + 1) = 1` (Equation (18)). -/
theorem isBasisCoprime_diag_iff (i j : ℕ) :
    IsBasisCoprime i j j ↔ Nat.gcd i (j + 1) = 1 := by
  simp only [isBasisCoprime_iff, Nat.gcd_self]

/-- Canonical partition `𝓓_μ ∪ 𝓝_μ` (Equations (18)–(19)) of the basis index set into
disjoint diagonal and off-diagonal parts. -/
def basisIndexSumEquiv (p q : ℕ) :
    BasisIndex p q ≃ DiagBasisIndex p q ⊕ OffDiagBasisIndex p q :=
  (Equiv.sumCompl (fun u : BasisIndex p q ↦ u.1.2.2.2.1 = u.1.2.2.2.2)).symm

/-- **Theorem 15 (countability)**: `BasisIndex p q` is countable. -/
theorem countable_basisIndex (p q : ℕ) : Countable (BasisIndex p q) :=
  inferInstance

/-- **Theorem 15 (infiniteness)**: for `0 < p` and `0 < q`, `BasisIndex p q` is
countably infinite (`n ↦ (0, 0, n + 1, (0, 0))`). -/
theorem infinite_basisIndex {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Infinite (BasisIndex p q) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨⟨⟨0, hp⟩, ⟨0, hq⟩, ⟨n + 1, Nat.succ_pos n⟩,
      ⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩⟩, by simp only [isBasisCoprime_iff, zero_add,
      Nat.gcd_self, Nat.gcd_one_right]⟩ : BasisIndex p q))
    fun m n h ↦ ?_
  have hval := congr_arg (fun u : BasisIndex p q ↦ u.1.2.2.1.1) h
  exact Nat.succ.inj hval

end BasisPartitionAndCardinality

end BasisIndependence

end Papers.arxiv_1608_01578
