module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Fracastoro, Sophie Marie Fosson,
   Enrico Magli, "Steerable Discrete Cosine Transform", arXiv:1610.09152 (v2),
   https://arxiv.org/abs/1610.09152, DOI: https://doi.org/10.1109/TIP.2016.2623489. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1610_09152.GraphSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Steerable Discrete Cosine Transform (SDCT) and Sparsifying Rotations

Formalization of Section 2.3 and Section 3 of Fracastoro, Fosson, and Magli,
*Steerable Discrete Cosine Transform* (`arXiv:1610.09152v2`).

## Main declarations

- `numRotPairs`: number of rotatable off-diagonal frequency pairs $p = n(n-1)/2$.
- `StrictLowerPair` / `zigzagPairEquiv`: canonical zigzag enumeration of the $p$ off-diagonal
  frequency pairs $(k, l)$ with $0 \le l < k \le n - 1$ (Figure 4).
- `dct2DMatrix`: the $n^2 \times n^2$ orthogonal 2D-DCT matrix $V = V(0)$.
- `diagFixedMatrix` / `rotOffDiagMatrix` / `sdctRotMatrix`: the decomposition
  $\mathrm{R}(\theta) = \Delta + \widetilde{\mathrm{R}}(\theta)$ into diagonal invariant modes
  and $2 \times 2$ Givens rotations (Equation (4)).
- `sdctMatrix` / `sdctTransform` / `invSdctTransform`: the Steerable DCT matrix
  $V(\theta) = V \mathrm{R}(\theta)$, forward transform $\mathbf{c} = V(\theta)^T \mathbf{f}$
  (Equation (5)), orthogonality, separable factorization
  $\mathbf{c} = \mathrm{R}(\theta)^T \mathbf{c}_{\mathrm{DCT}}$ (Equation (6)), and
  Laplacian eigenbasis invariance for all $\theta \in \mathbb{R}^p$.
- `sparsifyingAngle` / `exists_sparsifying_angles`: analytical sparsifying rotation angles
  (Equation (7)) nullifying at least $p = n(n-1)/2$ transform coefficients.

## Source correspondence

- `predef.tex` lines 212–305 (Section 2.3, Equations (4)–(6),
  Figure 4; Section 3, Equation (7)).
-/

public section

namespace Papers.arxiv_1610_09152

open Matrix SimpleGraph

section ZigzagPairs

/-- Number of off-diagonal rotated pairs `p = n * (n - 1) / 2` for an `n × n` block. -/
def numRotPairs (n : ℕ) : ℕ :=
  n * (n - 1) / 2

/-- Identity `2 * numRotPairs n = n * (n - 1)`. -/
theorem two_mul_numRotPairs (n : ℕ) : 2 * numRotPairs n = n * (n - 1) := by
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  exact Nat.two_mul_div_two_of_even heven

/-- Strict lower-triangular frequency pairs `(k, l) : Fin n × Fin n` with `l < k`. -/
abbrev StrictLowerPair (n : ℕ) : Type :=
  {q : Fin n × Fin n // q.2.val < q.1.val}

private def zigzagLt (n : ℕ) (a b : StrictLowerPair n) : Prop :=
  a.1.1.val + a.1.2.val < b.1.1.val + b.1.2.val ∨
    (a.1.1.val + a.1.2.val = b.1.1.val + b.1.2.val ∧
      if (a.1.1.val + a.1.2.val) % 2 = 1 then a.1.1.val < b.1.1.val
      else b.1.1.val < a.1.1.val)

private instance instDecidableZigzagLt (n : ℕ) : DecidableRel (zigzagLt n) := by
  intro a b
  unfold zigzagLt
  infer_instance

private lemma zigzagLt_irrefl (n : ℕ) (a : StrictLowerPair n) : ¬ zigzagLt n a a := by
  unfold zigzagLt
  split_ifs <;> omega

private lemma zigzagLt_trans (n : ℕ) {a b c : StrictLowerPair n}
    (hab : zigzagLt n a b) (hbc : zigzagLt n b c) : zigzagLt n a c := by
  unfold zigzagLt at hab hbc ⊢
  rcases hab with h1 | ⟨hs1, hk1⟩ <;> rcases hbc with h2 | ⟨hs2, hk2⟩
  · left; omega
  · left; omega
  · left; omega
  · right
    refine ⟨hs1.trans hs2, ?_⟩
    rw [hs1] at hk1
    split_ifs at hk1 hk2 ⊢ <;> omega

private lemma zigzagLt_trichotomous (n : ℕ) (a b : StrictLowerPair n) :
    zigzagLt n a b ∨ a = b ∨ zigzagLt n b a := by
  rcases Nat.lt_trichotomy (a.1.1.val + a.1.2.val) (b.1.1.val + b.1.2.val) with hlt | heq | hgt
  · left; exact Or.inl hlt
  · by_cases hp : (a.1.1.val + a.1.2.val) % 2 = 1
    · rcases Nat.lt_trichotomy a.1.1.val b.1.1.val with hklt | hkeq | hkgt
      · left; exact Or.inr ⟨heq, by simp [hp, hklt]⟩
      · right; left
        apply Subtype.ext; ext
        · exact hkeq
        · omega
      · right; right; exact Or.inr ⟨heq.symm, by simp [← heq, hp, hkgt]⟩
    · rcases Nat.lt_trichotomy a.1.1.val b.1.1.val with hklt | hkeq | hkgt
      · right; right; exact Or.inr ⟨heq.symm, by simp [← heq, hp, hklt]⟩
      · right; left
        apply Subtype.ext; ext
        · exact hkeq
        · omega
      · left; exact Or.inr ⟨heq, by simp [hp, hkgt]⟩
  · right; right; exact Or.inl hgt

@[instance_reducible]
private def zigzagLinearOrder (n : ℕ) : LinearOrder (StrictLowerPair n) where
  lt := zigzagLt n
  le a b := zigzagLt n a b ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | rfl <;> rcases hbc with h2 | rfl
    · exact Or.inl (zigzagLt_trans n h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hba | rfl)
      · exact zigzagLt_irrefl _ _ (zigzagLt_trans n h hba)
      · exact zigzagLt_irrefl _ _ h
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact False.elim (hnot (Or.inr rfl))
  le_antisymm a b hab hba := by
    rcases hab with h1 | rfl
    · rcases hba with h2 | rfl
      · exact False.elim (zigzagLt_irrefl n a (zigzagLt_trans n h1 h2))
      · rfl
    · rfl
  le_total a b := by
    rcases zigzagLt_trichotomous n a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun a b ↦
    if h : zigzagLt n a b then isTrue (Or.inl h)
    else if heq : a = b then isTrue (Or.inr heq)
    else isFalse (fun hle ↦ hle.elim h heq)

private lemma card_strictLowerPair (n : ℕ) :
    Fintype.card (StrictLowerPair n) = numRotPairs n := by
  classical
  have hcard_subtype :
      Fintype.card (StrictLowerPair n) =
        (Finset.univ.filter fun q : Fin n × Fin n ↦ q.2.val < q.1.val).card :=
    Fintype.card_subtype _
  let lower := Finset.univ.filter fun q : Fin n × Fin n ↦ q.2.val < q.1.val
  let upper := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1.val < q.2.val
  let off := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≠ q.2
  have hdisj : Disjoint lower upper := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2; omega
  have hunion : lower ∪ upper = off := by
    ext q
    simp only [lower, upper, off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, Fin.ext_iff]
    omega
  have heq_card : lower.card = upper.card := by
    refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨(q.2, q.1), hq, rfl⟩
  have hoff_card : off.card = n * (n - 1) := by
    have hcomp : off = Finset.univ \ (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2) := by
      ext q; simp [off]
    rw [hcomp, Finset.card_sdiff]
    have hdiag : (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2).card = n := by
      have hbij :
          (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2).card =
            (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q₁ h₁ q₂ h₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext h (h₁.symm.trans (h.trans h₂))
        · intro i _; exact ⟨(i, i), by simp, rfl⟩
      simpa using hbij
    have hsub :
        (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2) ⊆
          (Finset.univ : Finset (Fin n × Fin n)) := Finset.filter_subset _ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one]
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hsum : lower.card + upper.card = off.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcard_subtype]
  change lower.card = numRotPairs n
  have htwo := two_mul_numRotPairs n
  omega

/-- Canonical zigzag bijection `Fin (n * (n - 1) / 2) ≃ StrictLowerPair n` ordering all
strict-lower-triangular frequency pairs `(k, l)` (`l < k`) along antidiagonals `k + l` in
alternating directions, matching Figure 4. -/
noncomputable def zigzagPairEquiv (n : ℕ) : Fin (numRotPairs n) ≃ StrictLowerPair n :=
  (@Finset.orderIsoOfFin (StrictLowerPair n) (zigzagLinearOrder n)
    (Finset.univ : Finset (StrictLowerPair n)) (numRotPairs n)
    (by rw [Finset.card_univ, card_strictLowerPair])).toEquiv.trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)

end ZigzagPairs

section SteerableTransform

/-- The `n² × n²` 2D-DCT matrix `V = V(0)` whose columns are the orthonormal 2D-DCT basis
vectors `dct2DBasis n (k, l)`. -/
@[expose] noncomputable def dct2DMatrix (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun x q ↦ dct2DBasis n q x

/-- Entry formula `(dct2DMatrix n) x q = dct2DBasis n q x`. -/
@[simp, grind =]
theorem dct2DMatrix_apply (n : ℕ) (x q : Fin n × Fin n) :
    dct2DMatrix n x q = dct2DBasis n q x := rfl

/-- Orthogonality of the 2D-DCT matrix: `Vᵀ * V = 1`. -/
theorem dct2DMatrix_transpose_mul_self (n : ℕ) :
    (dct2DMatrix n)ᵀ * dct2DMatrix n = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, dct2DMatrix_apply]
  have hb := (dct2DBasis n).orthonormal
  rw [orthonormal_iff_ite] at hb
  have hinner :
      inner ℝ (dct2DBasis n p) (dct2DBasis n q) =
        ∑ x : Fin n × Fin n, (dct2DBasis n p : Fin n × Fin n → ℝ) x *
          (dct2DBasis n q : Fin n × Fin n → ℝ) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_comm]
  simpa [hinner] using hb p q

/-- Right orthogonality of the 2D-DCT matrix: `V * Vᵀ = 1`. -/
theorem dct2DMatrix_mul_transpose (n : ℕ) :
    dct2DMatrix n * (dct2DMatrix n)ᵀ = 1 :=
  mul_eq_one_comm.mp (dct2DMatrix_transpose_mul_self n)

/-- Diagonal fixed-mode matrix `Δ ∈ ℝ^{n² × n²}` (`predef.tex:246`), with `Δ_{(k,k),(k,k)} = 1`
for diagonal modes `k = l` and `0` elsewhere. -/
def diagFixedMatrix (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p = q ∧ p.1 = p.2 then 1 else 0

/-- Off-diagonal Givens rotation matrix `R̃(θ) ∈ ℝ^{n² × n²}` (`predef.tex:246`), rotating each
conjugate pair `(v^{(k,l)}, v^{(l,k)})` (`l < k`) by `θ_{k,l}`. -/
noncomputable def rotOffDiagMatrix (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if h : p.2.val < p.1.val then
      let r := (zigzagPairEquiv n).symm ⟨p, h⟩
      if q = p then Real.cos (θ r)
      else if q = (p.2, p.1) then Real.sin (θ r)
      else 0
    else if h' : p.1.val < p.2.val then
      let r := (zigzagPairEquiv n).symm ⟨(p.2, p.1), h'⟩
      if q = (p.2, p.1) then -Real.sin (θ r)
      else if q = p then Real.cos (θ r)
      else 0
    else 0

/-- Full SDCT rotation matrix `R(θ) = Δ + R̃(θ) ∈ ℝ^{n² × n²}` (`predef.tex:244`). -/
noncomputable def sdctRotMatrix (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  diagFixedMatrix n + rotOffDiagMatrix n θ

/-- Entry formula for `sdctRotMatrix n θ` on diagonal rows `p.1 = p.2`. -/
theorem sdctRotMatrix_apply_diag {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    {p : Fin n × Fin n} (hp : p.1 = p.2) (q : Fin n × Fin n) :
    sdctRotMatrix n θ p q = if p = q then 1 else 0 := by
  have hpval : p.1.val = p.2.val := congrArg Fin.val hp
  simp only [sdctRotMatrix, diagFixedMatrix, rotOffDiagMatrix, Matrix.add_apply, Matrix.of_apply,
    hp, and_true, dite_eq_right (fun (_ : p.2.val < p.2.val) ↦ by omega), add_zero]

/-- Entry formula for `sdctRotMatrix n θ` on strict lower-triangular rows `p.2.val < p.1.val`. -/
theorem sdctRotMatrix_apply_lower {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    {p : Fin n × Fin n} (hp : p.2.val < p.1.val) (q : Fin n × Fin n) :
    sdctRotMatrix n θ p q =
      let r := (zigzagPairEquiv n).symm ⟨p, hp⟩;
      if q = p then Real.cos (θ r)
      else if q = (p.2, p.1) then Real.sin (θ r)
      else 0 := by
  have hdiag : ¬ (p = q ∧ p.1 = p.2) := fun h ↦ by simp [h.2] at hp
  simp only [sdctRotMatrix, diagFixedMatrix, rotOffDiagMatrix, Matrix.add_apply, Matrix.of_apply,
    ite_eq_right (fun h ↦ False.elim (hdiag h)), zero_add]
  split_ifs <;> rfl

/-- Entry formula for `sdctRotMatrix n θ` on strict upper-triangular rows `p.1.val < p.2.val`. -/
theorem sdctRotMatrix_apply_upper {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    {p : Fin n × Fin n} (hp : p.1.val < p.2.val) (q : Fin n × Fin n) :
    sdctRotMatrix n θ p q =
      let r := (zigzagPairEquiv n).symm ⟨(p.2, p.1), hp⟩;
      if q = (p.2, p.1) then -Real.sin (θ r)
      else if q = p then Real.cos (θ r)
      else 0 := by
  have hdiag : ¬ (p = q ∧ p.1 = p.2) := fun h ↦ by simp [h.2] at hp
  simp only [sdctRotMatrix, diagFixedMatrix, rotOffDiagMatrix, Matrix.add_apply, Matrix.of_apply,
    ite_eq_right (fun h ↦ False.elim (hdiag h)),
    dite_eq_right (fun (_ : p.2.val < p.1.val) ↦ by omega), zero_add]
  split_ifs <;> rfl

/-- At `θ = 0`, the rotation matrix reduces to the identity `R(0) = 1`. -/
theorem sdctRotMatrix_zero (n : ℕ) : sdctRotMatrix n 0 = 1 := by
  ext p q
  rw [Matrix.one_apply]
  rcases Nat.lt_trichotomy p.2.val p.1.val with hlt | heq | hgt
  · rw [sdctRotMatrix_apply_lower 0 hlt q]
    have hneq : (p.2, p.1) ≠ p := by
      intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
    simp only [Pi.zero_apply, Real.cos_zero, Real.sin_zero]
    by_cases hqp : q = p
    · rw [hqp]; simp
    · by_cases hqswap : q = (p.2, p.1)
      · rw [hqswap]; simp [hneq, hneq.symm]
      · simp [hqp, hqswap, Ne.symm hqp]
  · exact sdctRotMatrix_apply_diag 0 (Fin.ext heq.symm) q
  · rw [sdctRotMatrix_apply_upper 0 hgt q]
    have hneq : (p.2, p.1) ≠ p := by
      intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
    simp only [Pi.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero]
    by_cases hqswap : q = (p.2, p.1)
    · rw [hqswap]; simp [hneq.symm]
    · by_cases hqp : q = p
      · rw [hqp]; simp [hneq.symm]
      · simp [hqswap, hqp, Ne.symm hqp]

/-- Action of `R(θ) *ᵥ c` on each frequency coordinate. -/
theorem sdctRotMatrix_mulVec_diag {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.1 = p.2) :
    (sdctRotMatrix n θ *ᵥ c) p = c p := by
  simp [Matrix.mulVec, dotProduct, sdctRotMatrix_apply_diag θ hp]

theorem sdctRotMatrix_mulVec_lower {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.2.val < p.1.val) :
    (sdctRotMatrix n θ *ᵥ c) p =
      let r := (zigzagPairEquiv n).symm ⟨p, hp⟩;
      Real.cos (θ r) * c p + Real.sin (θ r) * c (p.2, p.1) := by
  have hneq : (p.2, p.1) ≠ p := by
    intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
  simp only [Matrix.mulVec, dotProduct, sdctRotMatrix_apply_lower θ hp]
  rw [Finset.sum_eq_add p (p.2, p.1) hneq.symm]
  · simp [hneq]
  · rintro q _ ⟨hqp, hqswap⟩
    simp [hqp, hqswap]
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))
  · intro hswap_mem; exact False.elim (hswap_mem (Finset.mem_univ _))

theorem sdctRotMatrix_mulVec_upper {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.1.val < p.2.val) :
    (sdctRotMatrix n θ *ᵥ c) p =
      let r := (zigzagPairEquiv n).symm ⟨(p.2, p.1), hp⟩;
      -Real.sin (θ r) * c (p.2, p.1) + Real.cos (θ r) * c p := by
  have hneq : (p.2, p.1) ≠ p := by
    intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
  simp only [Matrix.mulVec, dotProduct, sdctRotMatrix_apply_upper θ hp]
  rw [Finset.sum_eq_add (p.2, p.1) p hneq]
  · simp [hneq.symm]
  · rintro q _ ⟨hqswap, hqp⟩
    simp [hqswap, hqp]
  · intro hswap_mem; exact False.elim (hswap_mem (Finset.mem_univ _))
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))

/-- Action of `R(θ)ᵀ *ᵥ c` on each frequency coordinate (`predef.tex:253`). -/
theorem sdctRotMatrix_transpose_mulVec_diag {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.1 = p.2) :
    ((sdctRotMatrix n θ)ᵀ *ᵥ c) p = c p := by
  have hpval : p.1.val = p.2.val := congrArg Fin.val hp
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single p]
  · simp [sdctRotMatrix_apply_diag θ hp p]
  · intro q _ hqp
    rcases Nat.lt_trichotomy q.2.val q.1.val with hlt | heq | hgt
    · have hneq : (q.2, q.1) ≠ p := by
        intro h
        have h1 : q.2.val = p.1.val := congrArg (fun r : Fin n × Fin n ↦ r.1.val) h
        have h2 : q.1.val = p.2.val := congrArg (fun r : Fin n × Fin n ↦ r.2.val) h
        omega
      simp [sdctRotMatrix_apply_lower θ hlt p, hqp.symm, hneq.symm]
    · have hq : q.1 = q.2 := Fin.ext heq.symm
      simp [sdctRotMatrix_apply_diag θ hq p, hqp]
    · have hneq : (q.2, q.1) ≠ p := by
        intro h
        have h1 : q.2.val = p.1.val := congrArg (fun r : Fin n × Fin n ↦ r.1.val) h
        have h2 : q.1.val = p.2.val := congrArg (fun r : Fin n × Fin n ↦ r.2.val) h
        omega
      simp [sdctRotMatrix_apply_upper θ hgt p, hqp.symm, hneq.symm]
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))

theorem sdctRotMatrix_transpose_mulVec_lower {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.2.val < p.1.val) :
    ((sdctRotMatrix n θ)ᵀ *ᵥ c) p =
      let r := (zigzagPairEquiv n).symm ⟨p, hp⟩;
      Real.cos (θ r) * c p - Real.sin (θ r) * c (p.2, p.1) := by
  have hneq : (p.2, p.1) ≠ p := by
    intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_add p (p.2, p.1) hneq.symm]
  · rw [sdctRotMatrix_apply_lower θ hp p, sdctRotMatrix_apply_upper (p := (p.2, p.1)) θ hp p]
    simp only [↓reduceIte]
    ring
  · rintro q _ ⟨hqp, hqswap⟩
    rcases Nat.lt_trichotomy q.2.val q.1.val with hlt | heq | hgt
    · have hswap_ne : (q.2, q.1) ≠ p := by
        intro h; apply hqswap
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [sdctRotMatrix_apply_lower θ hlt p, hqp.symm, hswap_ne.symm]
    · have hq : q.1 = q.2 := Fin.ext heq.symm
      simp [sdctRotMatrix_apply_diag θ hq p, hqp]
    · have hswap_ne : (q.2, q.1) ≠ p := by
        intro h; apply hqswap
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [sdctRotMatrix_apply_upper θ hgt p, hqp.symm, hswap_ne.symm]
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))
  · intro hswap_mem; exact False.elim (hswap_mem (Finset.mem_univ _))

theorem sdctRotMatrix_transpose_mulVec_upper {n : ℕ} (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) {p : Fin n × Fin n} (hp : p.1.val < p.2.val) :
    ((sdctRotMatrix n θ)ᵀ *ᵥ c) p =
      let r := (zigzagPairEquiv n).symm ⟨(p.2, p.1), hp⟩;
      Real.sin (θ r) * c (p.2, p.1) + Real.cos (θ r) * c p := by
  have hneq : (p.2, p.1) ≠ p := by
    intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_add (p.2, p.1) p hneq]
  · rw [sdctRotMatrix_apply_lower (p := (p.2, p.1)) θ hp p, sdctRotMatrix_apply_upper θ hp p]
    simp only [↓reduceIte, hneq.symm]
  · rintro q _ ⟨hqswap, hqp⟩
    rcases Nat.lt_trichotomy q.2.val q.1.val with hlt | heq | hgt
    · have hswap_ne : (q.2, q.1) ≠ p := by
        intro h; apply hqswap
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [sdctRotMatrix_apply_lower θ hlt p, hqp.symm, hswap_ne.symm]
    · have hq : q.1 = q.2 := Fin.ext heq.symm
      simp [sdctRotMatrix_apply_diag θ hq p, hqp]
    · have hswap_ne : (q.2, q.1) ≠ p := by
        intro h; apply hqswap
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [sdctRotMatrix_apply_upper θ hgt p, hqp.symm, hswap_ne.symm]
  · intro hswap_mem; exact False.elim (hswap_mem (Finset.mem_univ _))
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ p))

/-- Orthogonality of the SDCT rotation matrix: `R(θ)ᵀ * R(θ) = 1` for all `θ`. -/
theorem sdctRotMatrix_transpose_mul_self (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    (sdctRotMatrix n θ)ᵀ * sdctRotMatrix n θ = 1 := by
  ext p q
  have hcol :
      ((sdctRotMatrix n θ)ᵀ * sdctRotMatrix n θ) p q =
        ((sdctRotMatrix n θ)ᵀ *ᵥ (sdctRotMatrix n θ *ᵥ Pi.single q 1)) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol]
  rcases Nat.lt_trichotomy p.2.val p.1.val with hlt | heq | hgt
  · have hneq : (p.2, p.1) ≠ p := by
      intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
    rw [sdctRotMatrix_transpose_mulVec_lower θ _ hlt,
      sdctRotMatrix_mulVec_lower θ _ hlt,
      sdctRotMatrix_mulVec_upper (p := (p.2, p.1)) θ _
        (show (p.2, p.1).1.val < (p.2, p.1).2.val from hlt)]
    dsimp only
    have heta : (⟨((p.2, p.1).2, (p.2, p.1).1), hlt⟩ : StrictLowerPair n) = ⟨p, hlt⟩ := by
      ext <;> rfl
    rw [heta]
    set r := (zigzagPairEquiv n).symm ⟨p, hlt⟩
    have hpyth := Real.sin_sq_add_cos_sq (θ r)
    by_cases hqp : p = q
    · subst hqp
      rw [Matrix.one_apply_eq, Pi.single_eq_same, Pi.single_eq_of_ne hneq]
      nlinarith
    · by_cases hqswap : (p.2, p.1) = q
      · subst hqswap
        rw [Matrix.one_apply_ne hqp, Pi.single_eq_same, Pi.single_eq_of_ne hneq.symm]
        ring
      · rw [Matrix.one_apply_ne hqp, Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne hqswap]
        ring
  · have hp : p.1 = p.2 := Fin.ext heq.symm
    rw [sdctRotMatrix_transpose_mulVec_diag θ _ hp, sdctRotMatrix_mulVec_diag θ _ hp]
    simp [Matrix.one_apply, Pi.single_apply]
  · have hneq : (p.2, p.1) ≠ p := by
      intro h; have := congrArg Prod.fst h; simp only [Fin.ext_iff] at this; omega
    rw [sdctRotMatrix_transpose_mulVec_upper θ _ hgt,
      sdctRotMatrix_mulVec_lower (p := (p.2, p.1)) θ _
        (show (p.2, p.1).2.val < (p.2, p.1).1.val from hgt),
      sdctRotMatrix_mulVec_upper θ _ hgt]
    dsimp only
    set r := (zigzagPairEquiv n).symm ⟨(p.2, p.1), hgt⟩
    have hpyth := Real.sin_sq_add_cos_sq (θ r)
    by_cases hqp : p = q
    · subst hqp
      rw [Matrix.one_apply_eq, Pi.single_eq_same, Pi.single_eq_of_ne hneq]
      nlinarith
    · by_cases hqswap : (p.2, p.1) = q
      · subst hqswap
        rw [Matrix.one_apply_ne hqp, Pi.single_eq_same, Pi.single_eq_of_ne hneq.symm]
        ring
      · rw [Matrix.one_apply_ne hqp, Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne hqswap]
        ring

/-- Right orthogonality of the SDCT rotation matrix: `R(θ) * R(θ)ᵀ = 1` for all `θ`. -/
theorem sdctRotMatrix_mul_transpose (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    sdctRotMatrix n θ * (sdctRotMatrix n θ)ᵀ = 1 :=
  mul_eq_one_comm.mp (sdctRotMatrix_transpose_mul_self n θ)

/-- Steerable DCT transform matrix `V(θ) = V R(θ) ∈ ℝ^{n² × n²}` (`predef.tex:238`). -/
@[expose] noncomputable def sdctMatrix (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  dct2DMatrix n * sdctRotMatrix n θ

/-- Definitional expansion of `sdctMatrix`. -/
theorem sdctMatrix_def (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    sdctMatrix n θ = dct2DMatrix n * sdctRotMatrix n θ := rfl

/-- Forward Steerable DCT `c = V(θ)ᵀ *ᵥ f` (Equation (5)). -/
@[expose] noncomputable def sdctTransform (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (f : Fin n × Fin n → ℝ) : Fin n × Fin n → ℝ :=
  (sdctMatrix n θ)ᵀ *ᵥ f

/-- Definitional expansion of `sdctTransform`. -/
theorem sdctTransform_def (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (f : Fin n × Fin n → ℝ) :
    sdctTransform n θ f = (sdctMatrix n θ)ᵀ *ᵥ f := rfl

/-- Inverse Steerable DCT `f = V(θ) *ᵥ c`. -/
@[expose] noncomputable def invSdctTransform (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) : Fin n × Fin n → ℝ :=
  sdctMatrix n θ *ᵥ c

/-- Definitional expansion of `invSdctTransform`. -/
theorem invSdctTransform_def (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) :
    invSdctTransform n θ c = sdctMatrix n θ *ᵥ c := rfl

/-- At `θ = 0`, `V(0)` reduces to the classical 2D-DCT matrix `V`. -/
theorem sdctMatrix_zero (n : ℕ) : sdctMatrix n 0 = dct2DMatrix n := by
  simp [sdctMatrix, sdctRotMatrix_zero]

/-- Orthogonality of `V(θ)`: `V(θ)ᵀ * V(θ) = 1` for all `θ ∈ ℝ^p` (`predef.tex:386`). -/
theorem sdctMatrix_transpose_mul_self (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    (sdctMatrix n θ)ᵀ * sdctMatrix n θ = 1 := by
  calc
    (dct2DMatrix n * sdctRotMatrix n θ)ᵀ * (dct2DMatrix n * sdctRotMatrix n θ)
        = (sdctRotMatrix n θ)ᵀ * ((dct2DMatrix n)ᵀ * dct2DMatrix n) * sdctRotMatrix n θ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
          rw [dct2DMatrix_transpose_mul_self, Matrix.mul_one, sdctRotMatrix_transpose_mul_self]

/-- Right orthogonality of `V(θ)`: `V(θ) * V(θ)ᵀ = 1` for all `θ ∈ ℝ^p`. -/
theorem sdctMatrix_mul_transpose (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) :
    sdctMatrix n θ * (sdctMatrix n θ)ᵀ = 1 :=
  mul_eq_one_comm.mp (sdctMatrix_transpose_mul_self n θ)

/-- Exact reconstruction `V(θ) *ᵥ (V(θ)ᵀ *ᵥ f) = f` for all `θ`. -/
theorem invSdctTransform_sdctTransform (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (f : Fin n × Fin n → ℝ) :
    invSdctTransform n θ (sdctTransform n θ f) = f := by
  simp [invSdctTransform, sdctTransform, Matrix.mulVec_mulVec, sdctMatrix_mul_transpose]

/-- Separable factorization Equation (6) (`predef.tex:252`):
`c = R(θ)ᵀ *ᵥ c_DCT` where `c_DCT = sdctTransform n 0 f = Vᵀ *ᵥ f`. -/
theorem sdctTransform_eq_rot_dct (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (f : Fin n × Fin n → ℝ) :
    sdctTransform n θ f = (sdctRotMatrix n θ)ᵀ *ᵥ sdctTransform n 0 f := by
  simp [sdctTransform, sdctMatrix, sdctRotMatrix_zero, Matrix.transpose_mul,
    Matrix.mulVec_mulVec]

/-- Every column `q = (k, l)` of the Steerable DCT matrix `V(θ)` is an eigenvector of the grid
graph Laplacian `L(𝒫_n × 𝒫_n)` with eigenvalue `λ_{k,l} = λ_k + λ_l` (`predef.tex:267`). -/
theorem sdctMatrix_col_eigenvector (n : ℕ) (θ : Fin (numRotPairs n) → ℝ) (q : Fin n × Fin n) :
    (gridGraph n).lapMatrix ℝ *ᵥ (fun x ↦ sdctMatrix n θ x q) =
      gridEigenvalue n q.1.val q.2.val • (fun x ↦ sdctMatrix n θ x q) := by
  have hcol : (fun x ↦ sdctMatrix n θ x q) =
      dct2DMatrix n *ᵥ (fun p ↦ sdctRotMatrix n θ p q) := by
    ext x
    simp [sdctMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have heig_col : ∀ p : Fin n × Fin n,
      (gridGraph n).lapMatrix ℝ *ᵥ (fun x ↦ dct2DMatrix n x p) =
        gridEigenvalue n p.1.val p.2.val • (fun x ↦ dct2DMatrix n x p) :=
    fun p ↦ lapMatrix_mulVec_dct2DBasis n p.1 p.2
  rw [hcol]
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ y : Fin n × Fin n,
        (gridGraph n).lapMatrix ℝ x y *
          ∑ p : Fin n × Fin n, dct2DMatrix n y p * sdctRotMatrix n θ p q
      = ∑ p : Fin n × Fin n,
          ((gridGraph n).lapMatrix ℝ *ᵥ (fun y ↦ dct2DMatrix n y p)) x * sdctRotMatrix n θ p q := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hdef :
            ((gridGraph n).lapMatrix ℝ *ᵥ (fun y ↦ dct2DMatrix n y p)) x *
              sdctRotMatrix n θ p q =
            (∑ y : Fin n × Fin n, (gridGraph n).lapMatrix ℝ x y * dct2DMatrix n y p) *
              sdctRotMatrix n θ p q := rfl
        rw [hdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ p : Fin n × Fin n,
          gridEigenvalue n q.1.val q.2.val * (dct2DMatrix n x p * sdctRotMatrix n θ p q) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [heig_col p]
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases h0 : sdctRotMatrix n θ p q = 0
        · simp [h0]
        · have hlam : gridEigenvalue n p.1.val p.2.val = gridEigenvalue n q.1.val q.2.val := by
            rcases Nat.lt_trichotomy p.2.val p.1.val with hlt | heq | hgt
            · rw [sdctRotMatrix_apply_lower θ hlt q] at h0
              dsimp only at h0
              split_ifs at h0 with hqp hqswap
              · rw [hqp]
              · rw [hqswap]; exact gridEigenvalue_symm n p.1.val p.2.val
              · exact False.elim (h0 rfl)
            · have hp : p.1 = p.2 := Fin.ext heq.symm
              rw [sdctRotMatrix_apply_diag θ hp q] at h0
              split_ifs at h0 with hqp
              · rw [hqp]
              · exact False.elim (h0 rfl)
            · rw [sdctRotMatrix_apply_upper θ hgt q] at h0
              dsimp only at h0
              split_ifs at h0 with hqswap hqp
              · rw [hqswap]; exact gridEigenvalue_symm n p.1.val p.2.val
              · rw [hqp]
              · exact False.elim (h0 rfl)
          rw [hlam]
          ring
    _ = gridEigenvalue n q.1.val q.2.val *
          ∑ p : Fin n × Fin n, dct2DMatrix n x p * sdctRotMatrix n θ p q := by
        rw [← Finset.mul_sum]

end SteerableTransform

section SparsifyingRotation

/-- Analytical sparsifying angle (Equation (7), `predef.tex:285`) in `[0, π]`:
`arctan(c_{k,l} / c_{l,k})` (shifted by `+ π` when negative so that `θ ∈ [0, π]`, and `π / 2`
when `c_{l,k} = 0`). -/
noncomputable def sparsifyingAngle (c_kl c_lk : ℝ) : ℝ :=
  if c_lk = 0 then Real.pi / 2
  else if 0 ≤ c_kl / c_lk then Real.arctan (c_kl / c_lk)
  else Real.arctan (c_kl / c_lk) + Real.pi

/-- Every `sparsifyingAngle` lies in `[0, π]`. -/
theorem sparsifyingAngle_mem_Icc (c_kl c_lk : ℝ) :
    sparsifyingAngle c_kl c_lk ∈ Set.Icc 0 Real.pi := by
  unfold sparsifyingAngle
  split_ifs with h0 hpos
  · constructor <;> linarith [Real.pi_pos]
  · refine ⟨Real.arctan_nonneg.mpr hpos, ?_⟩
    linarith [Real.arctan_lt_pi_div_two (c_kl / c_lk), Real.pi_pos]
  · have hgt := Real.neg_pi_div_two_lt_arctan (c_kl / c_lk)
    have hlt := Real.arctan_lt_zero.mpr (not_le.mp hpos)
    constructor <;> linarith [Real.pi_pos]

/-- Annihilation identity (`predef.tex:293`): rotating `(c_{k,l}, c_{l,k})` by
`sparsifyingAngle c_kl c_lk` nullifies the first rotated coefficient `c'_{k,l} = 0`. -/
theorem cos_mul_sub_sin_mul_sparsifyingAngle (c_kl c_lk : ℝ) :
    Real.cos (sparsifyingAngle c_kl c_lk) * c_kl -
      Real.sin (sparsifyingAngle c_kl c_lk) * c_lk = 0 := by
  unfold sparsifyingAngle
  split_ifs with h0 hpos
  · simp [h0, Real.cos_pi_div_two]
  · rw [Real.cos_arctan, Real.sin_arctan]
    have hpos_den : 0 < Real.sqrt (1 + (c_kl / c_lk) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [h0, hpos_den.ne']
    ring
  · rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
    have hpos_den : 0 < Real.sqrt (1 + (c_kl / c_lk) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    field_simp [h0, hpos_den.ne']
    ring

/-- Energy conservation (`predef.tex:293`): all energy of the pair `(c_{k,l}, c_{l,k})` is
conveyed to `(c'_{l,k})² = c_{k,l}² + c_{l,k}²`. -/
theorem sq_sin_mul_add_cos_mul_sparsifyingAngle (c_kl c_lk : ℝ) :
    (Real.sin (sparsifyingAngle c_kl c_lk) * c_kl +
      Real.cos (sparsifyingAngle c_kl c_lk) * c_lk) ^ 2 = c_kl ^ 2 + c_lk ^ 2 := by
  have h0 := cos_mul_sub_sin_mul_sparsifyingAngle c_kl c_lk
  have hpyth := Real.sin_sq_add_cos_sq (sparsifyingAngle c_kl c_lk)
  nlinarith [sq_nonneg (Real.cos (sparsifyingAngle c_kl c_lk) * c_kl -
    Real.sin (sparsifyingAngle c_kl c_lk) * c_lk)]

/-- **Sparsifying Rotation Theorem** (`predef.tex:284-300`): for any image block
`img : Fin n × Fin n → ℝ`, there exists a rotation vector `θ ∈ [0, π]^p` (`p = n(n-1)/2`)
such that `(V(θ)ᵀ *ᵥ img) (k, l) = 0` for all `p` off-diagonal pairs `l < k`, and consequently
at most `n² - p` transform coefficients of `V(θ)ᵀ *ᵥ img` are non-zero. -/
theorem exists_sparsifying_angles (n : ℕ) (img : Fin n × Fin n → ℝ) :
    ∃ θ : Fin (numRotPairs n) → ℝ,
      (∀ r, θ r ∈ Set.Icc 0 Real.pi) ∧
      (∀ p : Fin n × Fin n, p.2.val < p.1.val → sdctTransform n θ img p = 0) ∧
      (Finset.univ.filter fun p : Fin n × Fin n ↦ sdctTransform n θ img p ≠ 0).card ≤
        n * n - numRotPairs n := by
  let c_dct := sdctTransform n 0 img
  let θ : Fin (numRotPairs n) → ℝ := fun r ↦
    let q := (zigzagPairEquiv n r).1
    sparsifyingAngle (c_dct q) (c_dct (q.2, q.1))
  have hmem : ∀ r, θ r ∈ Set.Icc 0 Real.pi := fun r ↦ sparsifyingAngle_mem_Icc _ _
  have hzero : ∀ p : Fin n × Fin n, p.2.val < p.1.val → sdctTransform n θ img p = 0 := by
    intro p hp
    rw [sdctTransform_eq_rot_dct, sdctRotMatrix_transpose_mulVec_lower θ c_dct hp]
    dsimp only
    have hr : θ ((zigzagPairEquiv n).symm ⟨p, hp⟩) =
        sparsifyingAngle (c_dct p) (c_dct (p.2, p.1)) := by
      simp [θ]
    rw [hr]
    exact cos_mul_sub_sin_mul_sparsifyingAngle (c_dct p) (c_dct (p.2, p.1))
  refine ⟨θ, hmem, hzero, ?_⟩
  let lowerSet := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val < p.1.val
  let nzSet := Finset.univ.filter fun p : Fin n × Fin n ↦ sdctTransform n θ img p ≠ 0
  have hsub : nzSet ⊆ Finset.univ \ lowerSet := by
    intro p hp
    simp only [nzSet, lowerSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    exact fun hlt ↦ hp (hzero p hlt)
  have hlow_card : lowerSet.card = numRotPairs n := by
    rw [← Fintype.card_subtype, card_strictLowerPair]
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hlow_card] at hcard_le
  exact hcard_le

end SparsifyingRotation

end Papers.arxiv_1610_09152
