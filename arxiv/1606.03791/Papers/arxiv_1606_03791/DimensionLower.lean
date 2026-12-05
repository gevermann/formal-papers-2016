module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Wenxia Li, Fan Lü, Martijn de
   Vries, "Univoque bases and Hausdorff dimensions", arXiv:1606.03791,
   https://arxiv.org/abs/1606.03791. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_03791.Preliminaries
public import Papers.arxiv_1606_03791.SubshiftEmbed

/-!
# Local Hausdorff Dimension Lower Bounds for Univoque Bases

Formalizes the Hölder Hausdorff dimension inequality, the Lipschitz comparison between local
univoque bases `U ∩ (q, r)` and their base-`(M + 1)` quasi-greedy projections, the follower-set
family `Γ_n'` above component right endpoints `q_0^*`, and Theorem 1.1 `(i) ↔ (iii)` of Kong, Li,
Lü, and de Vries (`arXiv:1606.03791`).

## Main declarations

* `Papers.arxiv_1606_03791.lemma35_dimH_ge_of_holderOn`,
  `Papers.arxiv_1606_03791.lemma35_dimH_ge_of_holder`: Hölder Hausdorff dimension bound.
* `Papers.arxiv_1606_03791.lemma36_dimH_univoqueBases_Ioo_ge`: Lipschitz dimension comparison on
  `U ∩ (q, r)`.
* `Papers.arxiv_1606_03791.gammaPrimeSet`,
  `Papers.arxiv_1606_03791.gammaPrimeSet_shift_bounds`,
  `Papers.arxiv_1606_03791.gammaPrimeSet_subset_image_quasiGreedyExp`,
  `Papers.arxiv_1606_03791.lemma37_dimH_univoqueBases_component_pos`: the family `Γ_n'` and
  `0 < dim_H (U ∩ (q_0^*, r))`.
* `Papers.arxiv_1606_03791.theorem11_i_iff_iii`: local Hausdorff dimension
  characterization of `U`.

## Source correspondence

* `main.tex`: Lemma 3.5 (`\label{lem:35}`, lines 640–647), Lemma 3.6 (`\label{lem:36}`) and
  Eq. `(3.7)` (`\label{eq:37}`, lines 649–689), Lemma 3.7 (`\label{lem:37}`), Eq. `(3.9)`
  (`\label{eq:39}`), and Eq. `(3.10)` (`\label{eq:310}`, lines 693–766), and Theorem 1.1
  `(i) ↔ (iii)` (`\label{th:11}`, lines 201–213 and 769–786).
-/

public section

namespace Papers.arxiv_1606_03791

open Filter Topology PaperLib.Real.BetaExpansion
open scoped ENNReal NNReal

section Lemma35

/-- If `f : X → Y` satisfies a `lam`-Hölder bound with constant `C > 0` and exponent `lam > 0` on
`s ⊆ X`, then `ENNReal.ofReal lam * dimH (f '' s) ≤ dimH s`. -/
theorem lemma35_dimH_ge_of_holderOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s : Set X} {f : X → Y} {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ lam) :
    ENNReal.ofReal lam * dimH (f '' s) ≤ dimH s := by
  have hhold : HolderOnWith (NNReal.mk C hC.le) (NNReal.mk lam hlam.le) f s := fun x hx y hy ↦ by
    change edist (f x) (f y) ≤ (ENNReal.ofNNReal (NNReal.mk C hC.le)) * edist x y ^ lam
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hlam.le,
      ← ENNReal.ofReal_eq_coe_nnreal hC.le, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hf x hx y hy)
  have hdim := hhold.dimH_image_le (show (0 : ℝ≥0) < NNReal.mk lam hlam.le from hlam)
  rw [← ENNReal.ofReal_eq_coe_nnreal hlam.le] at hdim
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hdim

/-- Global Hölder upper bound on Hausdorff dimension: if `dist (f x) (f y) ≤ C * dist x y ^ lam`
for all `x, y : X` with `C > 0` and `lam > 0`, then
`ENNReal.ofReal lam * dimH (Set.range f) ≤ dimH (Set.univ : Set X)`. -/
theorem lemma35_dimH_ge_of_holder {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y ^ lam) :
    ENNReal.ofReal lam * dimH (Set.range f) ≤ dimH (Set.univ : Set X) := by
  rw [← Set.image_univ]; exact lemma35_dimH_ge_of_holderOn hC hlam fun x _ y _ ↦ hf x y

end Lemma35

section Lemma36

private lemma piBase_sub_bounds_of_first_diff {M : ℕ} (hM : 0 < M)
    {α₁ α₂ : ℕ → Fin (M + 1)} {n : ℕ} (hpre : ∀ i < n, α₁ i = α₂ i) (hlt : α₁ n < α₂ n) :
    0 ≤ piBase ((M : ℝ) + 1) α₂ - piBase ((M : ℝ) + 1) α₁ ∧
      piBase ((M : ℝ) + 1) α₂ - piBase ((M : ℝ) + 1) α₁ ≤ 1 / ((M : ℝ) + 1) ^ n := by
  set B : ℝ := (M : ℝ) + 1
  have hB : 1 < B := by dsimp only [B]; exact_mod_cast Nat.succ_lt_succ hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM_top : (M : ℝ) / (B - 1) = 1 := by dsimp only [B]; rw [add_sub_cancel_right, div_self hM0]
  have h1 := piBase_eq_sum_add_shift hB α₁ (n + 1); rw [Finset.sum_range_succ] at h1
  have h2 := piBase_eq_sum_add_shift hB α₂ (n + 1); rw [Finset.sum_range_succ] at h2
  have hsum : (∑ i ∈ Finset.range n, (α₁ i : ℝ) / B ^ (i + 1)) =
      ∑ i ∈ Finset.range n, (α₂ i : ℝ) / B ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
  have hdiff : piBase B α₂ - piBase B α₁ = (((α₂ n : ℝ) - (α₁ n : ℝ)) +
      (piBase B (shiftSeq^[n + 1] α₂) - piBase B (shiftSeq^[n + 1] α₁))) / B ^ (n + 1) := by
    rw [h1, h2, hsum]; ring
  have hdig_ge : 1 ≤ (α₂ n : ℝ) - (α₁ n : ℝ) := by
    linarith [show ((α₁ n : ℕ) : ℝ) + 1 ≤ ((α₂ n : ℕ) : ℝ) by exact_mod_cast hlt]
  have hdig_le : (α₂ n : ℝ) - (α₁ n : ℝ) ≤ M := by
    linarith [show ((α₂ n : ℕ) : ℝ) ≤ M by exact_mod_cast Nat.le_of_lt_succ (α₂ n).2,
      (Nat.cast_nonneg (α₁ n : ℕ) : (0 : ℝ) ≤ _)]
  have ht1_nn : 0 ≤ piBase B (shiftSeq^[n + 1] α₁) := piBase_nonneg (by linarith) _
  have ht1_le : piBase B (shiftSeq^[n + 1] α₁) ≤ 1 := (piBase_le hB _).trans_eq hM_top
  have ht2_nn : 0 ≤ piBase B (shiftSeq^[n + 1] α₂) := piBase_nonneg (by linarith) _
  have ht2_le : piBase B (shiftSeq^[n + 1] α₂) ≤ 1 := (piBase_le hB _).trans_eq hM_top
  have hBpow : 0 < B ^ (n + 1) := by positivity
  have hB0 : B ≠ 0 := by positivity
  have hnum : ((α₂ n : ℝ) - (α₁ n : ℝ)) +
      (piBase B (shiftSeq^[n + 1] α₂) - piBase B (shiftSeq^[n + 1] α₁)) ≤ B := by
    dsimp only [B]; linarith
  rw [hdiff]
  exact ⟨div_nonneg (by linarith) hBpow.le,
    (div_le_div_of_nonneg_right hnum hBpow.le).trans_eq (by field_simp; ring)⟩

private lemma sum_range_sub_pow_le {M : ℕ} {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂)
    (α : ℕ → Fin (M + 1)) (m : ℕ) :
    (∑ i ∈ Finset.range m, ((α i : ℝ) / p₁ ^ (i + 1) - (α i : ℝ) / p₂ ^ (i + 1))) ≤
      (M : ℝ) * (p₂ - p₁) / ((p₁ - 1) * (p₂ - 1)) := by
  have hp₂ : 1 < p₂ := lt_trans hp₁ hp₁₂
  have hterm : ∀ i ∈ Finset.range m,
      (α i : ℝ) / p₁ ^ (i + 1) - (α i : ℝ) / p₂ ^ (i + 1) ≤
        (M : ℝ) / p₁ ^ (i + 1) - (M : ℝ) / p₂ ^ (i + 1) := fun i _ ↦ by
    have hpow : p₁ ^ (i + 1) ≤ p₂ ^ (i + 1) := pow_le_pow_left₀ (by linarith) hp₁₂.le (i + 1)
    have hinv : 1 / p₂ ^ (i + 1) ≤ 1 / p₁ ^ (i + 1) :=
      one_div_le_one_div_of_le (pow_pos (by linarith) _) hpow
    have hα : (α i : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (α i).2
    calc (α i : ℝ) / p₁ ^ (i + 1) - (α i : ℝ) / p₂ ^ (i + 1)
      _ = (α i : ℝ) * (1 / p₁ ^ (i + 1) - 1 / p₂ ^ (i + 1)) := by ring
      _ ≤ (M : ℝ) * (1 / p₁ ^ (i + 1) - 1 / p₂ ^ (i + 1)) :=
        mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hinv)
      _ = (M : ℝ) / p₁ ^ (i + 1) - (M : ℝ) / p₂ ^ (i + 1) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  let cM : ℕ → Fin (M + 1) := fun _ ↦ Fin.last M
  have hcM_shift : shiftSeq^[m] cM = cM := by ext k; simp [shiftSeq_iterate, cM]
  have hid1 := piBase_eq_sum_add_shift hp₁ cM m; rw [hcM_shift, piBase_const_last hp₁] at hid1
  have hid2 := piBase_eq_sum_add_shift hp₂ cM m; rw [hcM_shift, piBase_const_last hp₂] at hid2
  simp only [cM, Fin.val_last] at hid1 hid2
  have htail_le : ((M : ℝ) / (p₂ - 1)) / p₂ ^ m ≤ ((M : ℝ) / (p₁ - 1)) / p₁ ^ m := by
    rw [div_div, div_div]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg M)
      (mul_pos (by linarith) (pow_pos (by linarith) m)) ?_
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hp₁₂.le m)
      (pow_nonneg (by linarith) m) (by linarith)
  rw [Finset.sum_sub_distrib]
  have hsub_le : (∑ x ∈ Finset.range m, (M : ℝ) / p₁ ^ (x + 1)) -
      (∑ x ∈ Finset.range m, (M : ℝ) / p₂ ^ (x + 1)) ≤
      (M : ℝ) / (p₁ - 1) - (M : ℝ) / (p₂ - 1) := by linarith
  have hp1_ne : p₁ - 1 ≠ 0 := by linarith
  have hp2_ne : p₂ - 1 ≠ 0 := by linarith
  exact hsub_le.trans_eq (by field_simp; ring)

private lemma dist_piBase_quasiGreedyExp_le {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr1 : 1 < r) {K : ℕ} (hK : quasiGreedyExp M r K < Fin.last M)
    {p₁ p₂ : ℝ} (hp₁_univ : p₁ ∈ univoqueBases M) (hp₂_univ : p₂ ∈ univoqueBases M)
    (hp₁₂ : p₁ < p₂) (hp₂_r : p₂ < r) (hr_M : r < (M : ℝ) + 1) :
    dist (piBase ((M : ℝ) + 1) (quasiGreedyExp M p₁))
      (piBase ((M : ℝ) + 1) (quasiGreedyExp M p₂)) ≤
      (((M : ℝ) + 1) ^ (3 + K) / (komornikLoretiConst M - 1) ^ 2) * dist p₁ p₂ := by
  set B : ℝ := (M : ℝ) + 1
  have hB : 1 < B := by dsimp only [B]; exact_mod_cast Nat.succ_lt_succ hM
  obtain ⟨hp₁_1, hp₁_M⟩ := univoqueBases_subset_Ioc M hp₁_univ
  obtain ⟨hp₂_1, hp₂_M⟩ := univoqueBases_subset_Ioc M hp₂_univ
  set α₁ := quasiGreedyExp M p₁; set α₂ := quasiGreedyExp M p₂
  obtain ⟨n, hpre, hn_lt⟩ := lexLt_iff.mp
    (strictMonoOn_toLex_quasiGreedyExp hM ⟨hp₁_1.le, hp₁_M⟩ ⟨hp₂_1.le, hp₂_M⟩ hp₁₂)
  obtain ⟨hnn, hup⟩ := piBase_sub_bounds_of_first_diff hM hpre hn_lt
  rw [dist_comm (piBase B α₁), Real.dist_eq, abs_of_nonneg hnn,
    dist_comm p₁ p₂, Real.dist_eq, abs_of_pos (sub_pos.mpr hp₁₂)]
  refine hup.trans ?_
  let d_fin := appendZeroSeq (List.ofFn fun i : Fin (n + 1) ↦ α₂ i)
  have hlt_fin : toLex α₁ < toLex d_fin := lexLt_iff.mpr ⟨n,
    fun i hi ↦ (hpre i hi).trans
      (by dsimp only [d_fin]; rw [appendZeroSeq_of_lt _ (by simp; omega), List.getElem_ofFn]),
    by dsimp only [d_fin]; rw [appendZeroSeq_of_lt _ (by simp), List.getElem_ofFn]; exact hn_lt⟩
  have hsum_p₁ : 1 ≤ ∑ i ∈ Finset.range (n + 1), (α₂ i : ℝ) / p₁ ^ (i + 1) := by
    have hle := piBase_le_of_isQuasiGreedySeq_of_toLex_lt hp₁_1
      (isQuasiGreedySeq_quasiGreedyExp hM p₁ ⟨hp₁_1.le, hp₁_M⟩)
      (piBase_quasiGreedyExp hM hp₁_1 hp₁_M).le hlt_fin
    rw [piBase_quasiGreedyExp hM hp₁_1 hp₁_M, piBase_eq_sum_add_shift hp₁_1 d_fin (n + 1)] at hle
    have hzero : shiftSeq^[n + 1] d_fin = 0 := by
      simpa [d_fin] using shiftSeq_iterate_appendZeroSeq (List.ofFn fun i : Fin (n + 1) ↦ α₂ i)
    rw [hzero, piBase_zero, zero_div, add_zero] at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    dsimp only [d_fin]; rw [appendZeroSeq_of_lt _ (by simp [hi_lt]), List.getElem_ofFn]
  obtain ⟨m₀, hpre_r, hlt_r⟩ := lexLt_iff.mp
    (strictMonoOn_toLex_quasiGreedyExp hM ⟨hp₂_1.le, hp₂_M⟩ ⟨hr1.le, hr_M.le⟩ hp₂_r)
  obtain ⟨j₀, hj₀_le, hj₀_lt⟩ : ∃ j₀ ≤ K, α₂ j₀ < Fin.last M :=
    if hm₀ : m₀ ≤ K then ⟨m₀, hm₀, lt_of_lt_of_le hlt_r (Fin.le_last _)⟩
    else ⟨K, le_rfl, (hpre_r K (by omega)).trans_lt hK⟩
  have href_pos : 0 < reflectSeq α₂ j₀ := by
    rw [reflectSeq_apply, Fin.lt_def, Fin.val_zero, Fin.val_rev]
    have hlt_val : (α₂ j₀ : ℕ) < M := hj₀_lt; omega
  have hp₂_ltB : p₂ < B := hp₂_r.trans hr_M
  obtain ⟨m₁, hpre_s, hlt_s⟩ := lexLt_iff.mp
    (((mem_univoqueBases_iff_shift hM hp₂_1 hp₂_ltB).mp hp₂_univ (n + 1) (by omega)).1)
  obtain ⟨j₁, hj₁_le, hj₁_pos⟩ : ∃ j₁ ≤ K, 0 < shiftSeq^[n + 1] α₂ j₁ :=
    if hm₁ : m₁ ≤ K then ⟨m₁, hm₁, lt_of_le_of_lt (Fin.zero_le _) hlt_s⟩
    else ⟨j₀, hj₀_le, hpre_s j₀ (by omega) ▸ href_pos⟩
  have htail_ge : 1 / p₂ ^ (j₁ + 1) ≤ piBase p₂ (shiftSeq^[n + 1] α₂) := by
    have hsplit := piBase_eq_sum_add_shift hp₂_1 (shiftSeq^[n + 1] α₂) (j₁ + 1)
    rw [Finset.sum_range_succ] at hsplit
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range j₁, ((shiftSeq^[n + 1] α₂ i).1 : ℝ) / p₂ ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    have hrem_nn : 0 ≤ piBase p₂ (shiftSeq^[j₁ + 1] (shiftSeq^[n + 1] α₂)) / p₂ ^ (j₁ + 1) :=
      div_nonneg (piBase_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    have hdig1 : (1 : ℝ) ≤ ((shiftSeq^[n + 1] α₂ j₁).1 : ℝ) := by
      exact_mod_cast (hj₁_pos : 1 ≤ (shiftSeq^[n + 1] α₂ j₁).1)
    linarith [div_le_div_of_nonneg_right hdig1 (pow_nonneg (by linarith : 0 ≤ p₂) (j₁ + 1))]
  have htail_B : 1 / B ^ (n + 2 + K) ≤ piBase p₂ (shiftSeq^[n + 1] α₂) / p₂ ^ (n + 1) := by
    have hp₂_pow : p₂ ^ (j₁ + 1) * p₂ ^ (n + 1) ≤ B ^ (n + 2 + K) := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hp₂_1.le (by omega : j₁ + 1 + (n + 1) ≤ n + 2 + K)).trans
        (pow_le_pow_left₀ (by linarith) hp₂_ltB.le _)
    refine (one_div_le_one_div_of_le
      (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)) hp₂_pow).trans ?_
    rw [← div_div]; exact div_le_div_of_nonneg_right htail_ge (pow_nonneg (by linarith) _)
  have hpi₂ := piBase_quasiGreedyExp hM hp₂_1 hp₂_M
  rw [piBase_eq_sum_add_shift hp₂_1 α₂ (n + 1)] at hpi₂
  have hdiff_ge : 1 / B ^ (n + 2 + K) ≤
      ∑ i ∈ Finset.range (n + 1), ((α₂ i : ℝ) / p₁ ^ (i + 1) - (α₂ i : ℝ) / p₂ ^ (i + 1)) := by
    rw [Finset.sum_sub_distrib]; linarith
  have hkl_1 : 1 < komornikLoretiConst M := one_lt_komornikLoretiConst hM
  have hkl_p₁ := komornikLoretiConst_le_of_mem_univoqueBases hM hp₁_univ
  have hdenom : (komornikLoretiConst M - 1) ^ 2 ≤ (p₁ - 1) * (p₂ - 1) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hfrac_le : (M : ℝ) * (p₂ - p₁) / ((p₁ - 1) * (p₂ - 1)) ≤
      B * (p₂ - p₁) / (komornikLoretiConst M - 1) ^ 2 :=
    (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) (by linarith))
      (sq_pos_of_pos (by linarith)) hdenom).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (by linarith)) (sq_nonneg _))
  have hmain_low : 1 / B ^ (n + 2 + K) ≤ B * (p₂ - p₁) / (komornikLoretiConst M - 1) ^ 2 :=
    (hdiff_ge.trans (sum_range_sub_pow_le hp₁_1 hp₁₂ α₂ (n + 1))).trans hfrac_le
  have hmul := mul_le_mul_of_nonneg_left hmain_low (pow_nonneg (by linarith : 0 ≤ B) (2 + K))
  have hB0 : B ≠ 0 := by positivity
  have hlhs : B ^ (2 + K) * (1 / B ^ (n + 2 + K)) = 1 / B ^ n := by
    rw [show B ^ (n + 2 + K) = B ^ (2 + K) * B ^ n by rw [← pow_add]; congr 1; omega]; field_simp
  have hrhs : B ^ (2 + K) * (B * (p₂ - p₁) / (komornikLoretiConst M - 1) ^ 2) =
      (B ^ (3 + K) / (komornikLoretiConst M - 1) ^ 2) * (p₂ - p₁) := by
    rw [show 3 + K = (2 + K) + 1 by omega, pow_succ]; ring
  rwa [hlhs, hrhs] at hmul

/-- For any `q ∈ univoqueBases M \ {M + 1}` and `r ∈ (q, M + 1)`, the Hausdorff dimension of
`univoqueBases M ∩ (q, r)` is at least the Hausdorff dimension of its base-`(M + 1)` quasi-greedy
projection `π_{M+1}(α(univoqueBases M ∩ (q, r)))`. -/
theorem lemma36_dimH_univoqueBases_Ioo_ge {M : ℕ} (hM : 0 < M)
    {q : ℝ} (hq : q ∈ univoqueBases M \ {(M : ℝ) + 1}) {r : ℝ} (hr : r ∈ Set.Ioo q ((M : ℝ) + 1)) :
    dimH (piBase ((M : ℝ) + 1) '' (quasiGreedyExp M '' (univoqueBases M ∩ Set.Ioo q r))) ≤
      dimH (univoqueBases M ∩ Set.Ioo q r) := by
  have hr1 : 1 < r := lt_trans (univoqueBases_subset_Ioc M hq.1).1 hr.1
  have hlex_r : toLex (quasiGreedyExp M r) < toLex (quasiGreedyExp M ((M : ℝ) + 1)) :=
    strictMonoOn_toLex_quasiGreedyExp hM ⟨hr1.le, hr.2.le⟩ ⟨by linarith, le_rfl⟩ hr.2
  rw [quasiGreedyExp_add_one hM] at hlex_r
  obtain ⟨K, _, hK⟩ := lexLt_iff.mp hlex_r
  set C : ℝ := ((M : ℝ) + 1) ^ (3 + K) / (komornikLoretiConst M - 1) ^ 2
  have hkl : 1 < komornikLoretiConst M := one_lt_komornikLoretiConst hM
  have hC : 0 < C := div_pos (by positivity) (sq_pos_of_pos (by linarith))
  set s := univoqueBases M ∩ Set.Ioo q r
  let f : ℝ → ℝ := fun p ↦ piBase ((M : ℝ) + 1) (quasiGreedyExp M p)
  have hhold : ∀ p₁ ∈ s, ∀ p₂ ∈ s, dist (f p₁) (f p₂) ≤ C * dist p₁ p₂ ^ (1 : ℝ) := by
    intro p₁ hp₁ p₂ hp₂; rw [Real.rpow_one]
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · exact dist_piBase_quasiGreedyExp_le hM hr1 hK hp₁.1 hp₂.1 hlt hp₂.2.2 hr.2
    · simp
    · rw [dist_comm (f p₁), dist_comm p₁]
      exact dist_piBase_quasiGreedyExp_le hM hr1 hK hp₂.1 hp₁.1 hgt hp₁.2.2 hr.2
  simpa [f, Set.image_image] using lemma35_dimH_ge_of_holderOn hC zero_lt_one hhold

end Lemma36

section Lemma37

/-- The set `Γ_n'` of sequences over `{0, ..., M}` whose initial `2^{n+1} |t|` digits equal
`ξ_{n-1} (\overline{ξ_{n-1}}^+)^3` and whose `2^{n+1} |t|`-shift belongs to the follower set
`X_A^{(n)}(\overline{ξ_n})`. -/
def gammaPrimeSet {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : Set (ℕ → Fin (M + 1)) :=
  let u := gtmPrefix t (n - 1)
  let v := wordSucc (reflectWord u)
  {d | List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d j) = u ++ v ++ v ++ v ∧
    shiftSeq^[2 ^ (n + 1) * t.length] d ∈ inSubshiftXAFrom t n .reflXi}

/-- Definitional unfolding of `gammaPrimeSet`. -/
lemma gammaPrimeSet_def {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    gammaPrimeSet t n =
      let u := gtmPrefix t (n - 1)
      let v := wordSucc (reflectWord u)
      {d | List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d j) = u ++ v ++ v ++ v ∧
        shiftSeq^[2 ^ (n + 1) * t.length] d ∈ inSubshiftXAFrom t n .reflXi} := (rfl)

@[simp] lemma mem_gammaPrimeSet_iff {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ)
    (d : ℕ → Fin (M + 1)) :
    d ∈ gammaPrimeSet t n ↔
      List.ofFn (fun j : Fin (2 ^ (n + 1) * t.length) ↦ d j) =
        gtmPrefix t (n - 1) ++ wordSucc (reflectWord (gtmPrefix t (n - 1))) ++
          wordSucc (reflectWord (gtmPrefix t (n - 1))) ++
          wordSucc (reflectWord (gtmPrefix t (n - 1))) ∧
      shiftSeq^[2 ^ (n + 1) * t.length] d ∈ inSubshiftXAFrom t n .reflXi := Iff.rfl

private abbrev gammaWord4 {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) :=
  let u := gtmPrefix t (n - 1)
  let v := wordSucc (reflectWord u)
  u ++ v ++ v ++ v

private abbrev gammaWord5 {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) :=
  gammaWord4 t n ++ reflectWord (gtmPrefix t (n - 1))

private lemma gammaWord4_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (gammaWord4 t n).length = 4 * (2 ^ (n - 1) * t.length) := by
  simp only [gammaWord4, List.length_append, wordSucc_length, reflectWord_length,
    gtmPrefix_length]; ring

private lemma gammaWord4_length_eq_pow {M : ℕ} (t : List (Fin (M + 1))) {n : ℕ} (hn : 1 ≤ n) :
    (gammaWord4 t n).length = 2 ^ (n + 1) * t.length := by
  rw [gammaWord4_length, show n + 1 = (n - 1) + 2 by omega, pow_add]; ring

private lemma gammaWord5_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (gammaWord5 t n).length = 5 * (2 ^ (n - 1) * t.length) := by
  simp only [gammaWord5, gammaWord4, List.length_append, wordSucc_length, reflectWord_length,
    gtmPrefix_length]; ring

private lemma mem_gammaPrimeSet_iff_prependWord {M : ℕ} (t : List (Fin (M + 1))) {n : ℕ}
    (hn : 1 ≤ n) (d : ℕ → Fin (M + 1)) :
    d ∈ gammaPrimeSet t n ↔
      ∃ e ∈ inSubshiftXAFrom t n .reflXi, d = prependWord (gammaWord4 t n) e := by
  have hw_len : (gammaWord4 t n).length = 2 ^ (n + 1) * t.length := gammaWord4_length_eq_pow t hn
  rw [mem_gammaPrimeSet_iff]
  constructor
  · rintro ⟨hpref, hshift⟩
    refine ⟨shiftSeq^[2 ^ (n + 1) * t.length] d, hshift, funext fun k ↦ ?_⟩
    by_cases hk : k < (gammaWord4 t n).length
    · rw [prependWord_of_lt _ _ hk]
      have hget := congrArg (fun l ↦ l[k]?) hpref
      rw [List.getElem?_eq_getElem (by simp [hw_len ▸ hk]), List.getElem?_eq_getElem hk,
        List.getElem_ofFn] at hget
      exact Option.some.inj hget
    · rw [prependWord_of_le _ _ (by omega), shiftSeq_iterate, hw_len,
        Nat.sub_add_cancel (by omega)]
  · rintro ⟨e, he, rfl⟩
    refine ⟨List.ext_getElem (by rw [List.length_ofFn, hw_len]) fun j _ hj₂ ↦ ?_, ?_⟩
    · rw [List.getElem_ofFn, prependWord_of_lt _ _ hj₂]
    · rw [← hw_len, shiftSeq_iterate_prependWord]; exact he

private lemma gammaWord5_blocks {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    let u := gtmPrefix t (n - 1); let v := wordSucc (reflectWord u)
    let L := 2 ^ (n - 1) * t.length
    (∀ idx (hidx : idx < L), (gammaWord5 t n)[idx]'(by rw [gammaWord5_length]; omega) =
      u[idx]'(by rw [gtmPrefix_length]; exact hidx)) ∧
    (∀ q_blk (hq : q_blk < 3) idx (hidx : idx < L),
      (gammaWord5 t n)[(q_blk + 1) * L + idx]'(by
        match q_blk, hq with | 0, _ | 1, _ | 2, _ => rw [gammaWord5_length]; omega) =
      v[idx]'(by rw [wordSucc_length, reflectWord_length, gtmPrefix_length]; exact hidx)) ∧
    (∀ idx (hidx : idx < L), (gammaWord5 t n)[4 * L + idx]'(by rw [gammaWord5_length]; omega) =
      (reflectWord u)[idx]'(by rw [reflectWord_length, gtmPrefix_length]; exact hidx)) := by
  dsimp only [gammaWord5, gammaWord4]
  refine ⟨fun idx hidx ↦ ?_, fun q_blk hq idx hidx ↦ ?_, fun idx hidx ↦ ?_⟩
  · iterate 4 rw [List.getElem_append_left (by simp [gtmPrefix_length]; omega)]
  · match q_blk, hq with
    | 0, _ =>
      simp only [Nat.zero_add, one_mul]
      iterate 3 rw [List.getElem_append_left (by simp [gtmPrefix_length]; omega)]
      rw [List.getElem_append_right (by simp [gtmPrefix_length])]; congr 1; simp [gtmPrefix_length]
    | 1, _ =>
      simp only [show 1 + 1 = 2 from rfl]
      iterate 2 rw [List.getElem_append_left (by simp [gtmPrefix_length]; omega)]
      rw [List.getElem_append_right (by simp [gtmPrefix_length]; omega)]
      congr 1; simp [gtmPrefix_length]; omega
    | 2, _ =>
      simp only [show 2 + 1 = 3 from rfl]
      rw [List.getElem_append_left (by simp [gtmPrefix_length]; omega),
        List.getElem_append_right (by simp [gtmPrefix_length]; omega)]
      congr 1; simp [gtmPrefix_length]; omega
  · rw [List.getElem_append_right (by simp [gtmPrefix_length]; omega)]
    congr 1; simp [gtmPrefix_length]; omega

private lemma word_shift_bounds_case_a {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) (m : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 2 ^ m * t.length) :
    let u := gtmPrefix t m; let v := wordSucc (reflectWord u)
    wordLt (reflectWord u) (u.drop j ++ v.take j) ∧ wordLt (u.drop j ++ v.take j) u := by
  dsimp only; set u := gtmPrefix t m; set v := wordSucc (reflectWord u); set L := 2 ^ m * t.length
  have hu_len : u.length = L := gtmPrefix_length t m
  have hv_len : v.length = L := by simp [v, hu_len]
  have hineq := gtmPrefix_ineq ht m j hj
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (L - j) u, reflectWord_append]
    exact wordLt_append_left
      (by simp only [reflectWord_length, List.length_take, List.length_drop, hu_len]; omega) hineq.1
  · conv_rhs => rw [← List.take_append_drop (L - j) u]
    rw [wordLt_append_iff (by simp only [List.length_drop, List.length_take, hu_len]; omega)
      (by simp only [List.length_take, hv_len, List.length_drop, hu_len]; omega)]
    rcases (wordLe_iff_eq_or_wordLt (by simp)).mp hineq.2 with heq | hlt
    · right; refine ⟨heq, ?_⟩
      rw [take_wordSucc_of_lt _ (by simp only [reflectWord_length, hu_len]; exact hj),
        list_take_reflectWord_comm]
      have hineq_rev := (gtmPrefix_ineq ht m (L - j) (by omega)).1
      rwa [show 2 ^ m * t.length - (L - j) = j by dsimp only [L]; omega] at hineq_rev
    · exact Or.inl hlt

private lemma word_shift_bounds_case_bcd {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < 2 ^ m * t.length) :
    let u := gtmPrefix t m; let v := wordSucc (reflectWord u)
    wordLt (reflectWord u) (v.drop k ++ v.take k) ∧ wordLt (v.drop k ++ v.take k) u := by
  dsimp only; set u := gtmPrefix t m; set v := wordSucc (reflectWord u); set L := 2 ^ m * t.length
  have hu_len : u.length = L := gtmPrefix_length t m
  have hv_len : v.length = L := by simp [v, hu_len]
  have href_ne : reflectWord u ≠ [] := by simpa using gtmPrefix_ne_nil ht.ne_nil m
  have href_last : (reflectWord u).getLast href_ne < Fin.last M :=
    reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt m
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [List.drop_zero, List.take_zero, List.append_nil]
    have hL_ge2 : 2 ≤ L := by
      simpa [L] using Nat.mul_le_mul (Nat.pow_le_pow_right zero_lt_two hm) ht.length_pos
    refine ⟨wordLt_wordSucc href_ne href_last, (wordLt_iff_of_length_eq
      (hv_len.trans hu_len.symm)).mpr ⟨0, by rw [hv_len]; omega,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩⟩
    rw [wordSucc_getElem_of_lt _ (by simp only [reflectWord_length, hu_len]; omega),
      reflectWord_getElem, show u[0]'(by rw [hu_len]; omega) = gtmLimit t 0 from
        (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil m 0 (by omega)).symm]
    exact gtmLimit_zero_rev_lt_of_isAdmissibleBlock ht
  · have hineq := gtmPrefix_ineq ht m k hk
    have hv_drop : v.drop k = wordSucc (reflectWord (u.drop k)) := by
      rw [wordSucc_drop_eq_drop_wordSucc (by simp only [reflectWord_length, hu_len]; exact hk),
        list_drop_reflectWord_comm]
    have hdrop_ne : u.drop k ≠ [] :=
      List.ne_nil_of_length_pos (by simp only [List.length_drop, hu_len]; omega)
    have hdrop_ref_ne : reflectWord (u.drop k) ≠ [] := by simpa using hdrop_ne
    have hdrop_ref_last : (reflectWord (u.drop k)).getLast hdrop_ref_ne < Fin.last M := by
      simp only [← list_drop_reflectWord_comm, List.getLast_drop]; exact href_last
    have hlen_sub : (u.drop k).length = (reflectWord (u.take (L - k))).length := by
      simp only [reflectWord_length, List.length_take, List.length_drop, hu_len]; omega
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop (L - k) u, reflectWord_append]
      refine wordLt_append_left (by
        simp only [reflectWord_length, List.length_take, List.length_drop, hv_len, hu_len]; omega)
        ?_
      rw [hv_drop]
      exact wordLt_of_wordLe_of_wordLt ((wordLe_reflectWord_iff
        (by simp only [List.length_drop, List.length_take, gtmPrefix_length]; omega)).mpr hineq.2)
        (wordLt_wordSucc hdrop_ref_ne hdrop_ref_last)
    · conv_rhs => rw [← List.take_append_drop (L - k) u]
      rw [wordLt_append_iff
        (by simp only [List.length_drop, List.length_take, hu_len, hv_len]; omega)
        (by simp only [List.length_take, hv_len, List.length_drop, hu_len]; omega)]
      have hle_drop : wordLe (v.drop k) (u.take (L - k)) := by
        rw [hv_drop]; refine (wordSucc_le_iff_wordLt hdrop_ref_ne
          (by simp only [reflectWord_length, List.length_drop, List.length_take, hu_len]; omega)
          hdrop_ref_last).mpr ?_
        rw [← reflectWord_reflectWord (u.take (L - k)), wordLt_reflectWord_iff hlen_sub]
        exact hineq.1
      rcases (wordLe_iff_eq_or_wordLt
        (by simp only [List.length_drop, List.length_take, hu_len, hv_len]; omega)).mp hle_drop
        with heq | hlt
      · right; refine ⟨heq, ?_⟩
        rw [take_wordSucc_of_lt _ (by simp only [reflectWord_length, hu_len]; exact hk),
          list_take_reflectWord_comm]
        have hineq_rev := (gtmPrefix_ineq ht m (L - k) (by omega)).1
        rwa [show 2 ^ m * t.length - (L - k) = k by dsimp only [L]; omega] at hineq_rev
      · exact Or.inl hlt

private lemma gammaPrimePrefix_gt_gtmPrefix {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) :
    wordLt (gtmPrefix t (n + 1)) (gammaWord4 t n) := by
  dsimp only [gammaWord4]; set m := n - 1; set u := gtmPrefix t m; set v := wordSucc (reflectWord u)
  have hu_ne : u ≠ [] := gtmPrefix_ne_nil ht.ne_nil m
  have hu_pos : 0 < u.getLast hu_ne := gtmPrefix_getLast_pos ht.ne_nil ht.getLast_lt m
  have href_ne : reflectWord u ≠ [] := by simpa [u] using hu_ne
  have hgp_n : gtmPrefix t n = u ++ v := by
    rw [show n = m + 1 by omega, gtmPrefix_succ ht.ne_nil ht.getLast_lt m]
  have hsucc_n : wordSucc (reflectWord (gtmPrefix t n)) = reflectWord u ++ u := by
    rw [hgp_n, reflectWord_append, show reflectWord v = wordPred u by
      simp [v, reflectWord_wordSucc, reflectWord_reflectWord],
      wordSucc_append_of_ne_nil _ (by simpa using hu_ne), wordSucc_wordPred hu_ne hu_pos]
  rw [gtmPrefix_succ ht.ne_nil ht.getLast_lt n, hsucc_n, hgp_n,
    show u ++ v ++ v ++ v = (u ++ v) ++ (v ++ v) by simp only [List.append_assoc]]
  exact wordLt_append_right (by simp [v]) (wordLt_append_left (by simp [v])
    (wordLt_wordSucc href_ne (reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt m)))

private lemma gammaPrimeSet_prefix_five {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 1 ≤ n) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ gammaPrimeSet t n) :
    ∀ idx (hidx : idx < (gammaWord5 t n).length), d idx = (gammaWord5 t n)[idx] := by
  obtain ⟨e, he, hd_eq⟩ := (mem_gammaPrimeSet_iff_prependWord t hn d).mp hd
  obtain ⟨s, hs0, _, hs_dig⟩ := (mem_inSubshiftXAFrom_iff t n .reflXi e).mp he
  have hw₄_len := gammaWord4_length t n
  have h2L : 2 ^ n * t.length = 2 * (2 ^ (n - 1) * t.length) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hgp_n : gtmPrefix t n =
      gtmPrefix t (n - 1) ++ wordSucc (reflectWord (gtmPrefix t (n - 1))) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact gtmPrefix_succ ht.ne_nil ht.getLast_lt (n - 1)
  intro idx hidx
  have hidx_5L : idx < 5 * (2 ^ (n - 1) * t.length) := (gammaWord5_length t n) ▸ hidx
  rw [hd_eq]
  by_cases h4 : idx < (gammaWord4 t n).length
  · rw [prependWord_of_lt _ e h4]; exact (List.getElem_append_left h4).symm
  · rw [prependWord_of_le _ e (by omega), List.getElem_append_right (by omega)]
    have he_val := hs_dig 0 (idx - (gammaWord4 t n).length) (by omega)
    rw [zero_mul, zero_add] at he_val; rw [he_val]
    have hs_blk : subshiftBlock t n (s 0) = reflectWord (gtmPrefix t (n - 1)) ++
        reflectWord (wordSucc (reflectWord (gtmPrefix t (n - 1)))) := by
      rw [hs0, subshiftBlock_reflXi, hgp_n, reflectWord_append]
    exact (List.getElem_of_eq hs_blk _).trans
      (List.getElem_append_left (by rw [reflectWord_length, gtmPrefix_length]; omega))

private lemma upperBaseSeq_lt_of_mem_gammaPrimeSet {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn1 : 1 ≤ n) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ gammaPrimeSet t n) :
    toLex (upperBaseSeq t n) < toLex d ∧ toLex (gtmLimit t) < toLex d := by
  have hlen : (gtmPrefix t (n + 1)).length = (gammaWord4 t n).length := by
    rw [gtmPrefix_length, gammaWord4_length_eq_pow t hn1]
  have hgt := gammaPrimePrefix_gt_gtmPrefix ht hn1
  have hd4 : ∀ idx (hidx : idx < (gammaWord4 t n).length), d idx = (gammaWord4 t n)[idx] :=
    fun idx hidx ↦ (gammaPrimeSet_prefix_five ht hn1 hd idx (by
      rw [gammaWord5_length]; rw [gammaWord4_length] at hidx; omega)).trans
      (List.getElem_append_left hidx)
  have hgtm : ∀ i (hi : i < (gtmPrefix t (n + 1)).length),
      gtmLimit t i = (gtmPrefix t (n + 1))[i] := fun i hi ↦
    gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) i (by simpa [gtmPrefix_length] using hi)
  refine ⟨lexLt_of_prefix_wordLt hlen hgt (fun i hi ↦ ?_) hd4,
    lexLt_of_prefix_wordLt hlen hgt hgtm hd4⟩
  exact (upperBaseSeq_agree_gtmLimit_two_mul ht n i
    (by simpa [gtmPrefix_length] using hi)).trans (hgtm i hi)

private lemma lt_upperBaseSeq_of_mem_gammaPrimeSet {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {n : ℕ} (hn1 : 1 ≤ n) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ gammaPrimeSet t n) :
    toLex d < toLex (upperBaseSeq t (n - 1)) := by
  obtain ⟨hb0, hb_mid, hb4⟩ := gammaWord5_blocks t n
  have hw₅ := gammaPrimeSet_prefix_five ht hn1 hd
  have hw₅_len := gammaWord5_length t n
  set L := 2 ^ (n - 1) * t.length
  have hL_pos : 0 < L := Nat.mul_pos (pow_pos zero_lt_two (n - 1)) ht.length_pos
  have href_ne : reflectWord (gtmPrefix t (n - 1)) ≠ [] := by
    simpa using gtmPrefix_ne_nil ht.ne_nil (n - 1)
  obtain ⟨k₀, hk₀_len, hk₀_pre, hk₀_lt⟩ := (wordLt_iff_of_length_eq (by simp)).mp
    (wordLt_wordSucc href_ne (reflect_gtmPrefix_getLast_lt ht.ne_nil ht.getLast_lt (n - 1)))
  have hk₀_L : k₀ < L := by simpa [gtmPrefix_length] using hk₀_len
  have hv_len : (wordSucc (reflectWord (gtmPrefix t (n - 1)))).length = L := by
    simp [gtmPrefix_length]; rfl
  refine lexLt_iff.mpr ⟨4 * L + k₀, fun i hi ↦ ?_, ?_⟩
  · rw [hw₅ i (by rw [hw₅_len]; omega), upperBaseSeq_apply ht.ne_nil (n - 1)]
    by_cases hi1 : i < L
    · rw [prependWord_of_lt _ _ (by rw [gtmPrefix_length]; exact hi1)]; exact hb0 i hi1
    · rw [prependWord_of_le _ _ (by rw [gtmPrefix_length]; omega), periodicSeq_apply]
      simp only [gtmPrefix_length]
      by_cases hi4 : i < 4 * L
      · set q_idx := (i - L) / L; set r_idx := (i - L) % L
        have hq_lt : q_idx < 3 := Nat.div_lt_of_lt_mul (by omega)
        have hr_lt : r_idx < L := Nat.mod_lt _ hL_pos
        have hi_eq : i = (q_idx + 1) * L + r_idx := calc
          i = L + (i - L) := by omega
          _ = L + (q_idx * L + r_idx) := by rw [← Nat.div_add_mod' (i - L) L]
          _ = (q_idx + 1) * L + r_idx := by ring
        have hget : (gammaWord5 t n)[i]'(by rw [hw₅_len]; omega) =
            (gammaWord5 t n)[(q_idx + 1) * L + r_idx]'(by
              match q_idx, hq_lt with | 0, _ | 1, _ | 2, _ => rw [hw₅_len]; omega) := by congr 1
        rw [hget, hb_mid q_idx hq_lt r_idx hr_lt]; congr 1; simp only [hv_len]; rfl
      · set j := i - 4 * L
        have hget : (gammaWord5 t n)[i]'(by rw [hw₅_len]; omega) =
            (gammaWord5 t n)[4 * L + j]'(by rw [hw₅_len]; omega) := by congr 1; omega
        rw [hget, hb4 j (by omega), hk₀_pre j (by omega)]; congr 1
        rw [hv_len, show i - L = j + 3 * L by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
  · rw [hw₅ (4 * L + k₀) (by rw [hw₅_len]; omega), hb4 k₀ hk₀_L,
      upperBaseSeq_apply ht.ne_nil (n - 1),
      prependWord_of_le _ _ (by rw [gtmPrefix_length]; omega), periodicSeq_apply]
    have hmod : (4 * L + k₀ - (gtmPrefix t (n - 1)).length) %
        (wordSucc (reflectWord (gtmPrefix t (n - 1)))).length = k₀ := by
      rw [gtmPrefix_length, hv_len, show 4 * L + k₀ - L = k₀ + 3 * L by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk₀_L]
    simpa only [hmod] using hk₀_lt

/-- Every sequence `d ∈ gammaPrimeSet t n` (for `n ≥ 2` and admissible `t`) satisfies the strict
two-sided shift inequalities `reflectSeq d <_{lex} shiftSeq^[j] d <_{lex} d` for all `j ≥ 1`. -/
theorem gammaPrimeSet_shift_bounds {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {n : ℕ} (hn : 2 ≤ n) {d : ℕ → Fin (M + 1)} (hd : d ∈ gammaPrimeSet t n) :
    ∀ j ≥ 1, toLex (reflectSeq d) < toLex (shiftSeq^[j] d) ∧ toLex (shiftSeq^[j] d) < toLex d := by
  have hn1 : 1 ≤ n := by omega
  set u := gtmPrefix t (n - 1); set v := wordSucc (reflectWord u)
  set L := 2 ^ (n - 1) * t.length
  have hu_len : u.length = L := gtmPrefix_length t (n - 1)
  have hv_len : v.length = L := by simp [v, hu_len]
  have href_len : (reflectWord u).length = L := (reflectWord_length u).trans hu_len
  have hL_pos : 0 < L := Nat.mul_pos (pow_pos zero_lt_two (n - 1)) ht.length_pos
  have hw₅ := gammaPrimeSet_prefix_five ht hn1 hd
  have hw₅_len := gammaWord5_length t n
  obtain ⟨hb0, hb_mid, hb4⟩ := gammaWord5_blocks t n
  have hd_u : ∀ i (hi : i < u.length), d i = u[i] := fun i hi ↦
    (hw₅ i (by rw [hw₅_len]; rw [hu_len] at hi; omega)).trans
      (hb0 i (by rw [gtmPrefix_length] at hi; exact hi))
  have href_u : ∀ i (hi : i < (reflectWord u).length), reflectSeq d i = (reflectWord u)[i] :=
    fun i hi ↦ by rw [reflectSeq_apply, hd_u i (by simpa using hi), reflectWord_getElem]
  intro j hj1
  by_cases hjL : j < L
  · have hcase_a := word_shift_bounds_case_a ht (n - 1) hj1 hjL; dsimp only at hcase_a
    let wj := u.drop j ++ v.take j
    have hwj_len : wj.length = L := by
      simp only [wj, List.length_append, List.length_drop, List.length_take, hu_len, hv_len]; omega
    have hagree : ∀ i (hi : i < wj.length), shiftSeq^[j] d i = wj[i] := fun i hi ↦ by
      have hiL : i < L := hwj_len ▸ hi
      rw [shiftSeq_iterate, hw₅ (i + j) (by rw [hw₅_len]; omega)]
      by_cases hij : i < L - j
      · refine (hb0 (i + j) (by omega)).trans ?_
        dsimp only [wj]
        rw [List.getElem_append_left (by simp only [List.length_drop, hu_len]; exact hij),
          List.getElem_drop]; congr 1; omega
      · have hget : (gammaWord5 t n)[i + j]'(by rw [hw₅_len]; omega) =
            (gammaWord5 t n)[(0 + 1) * L + (i - (L - j))]'(by rw [hw₅_len]; omega) := by
          congr 1; omega
        rw [hget, hb_mid 0 (by omega) (i - (L - j)) (by omega)]; dsimp only [wj]
        rw [List.getElem_append_right (by simp only [List.length_drop, hu_len]; omega),
          List.getElem_take]; congr 1; simp only [List.length_drop, hu_len]
    exact ⟨lexLt_of_prefix_wordLt (href_len.trans hwj_len.symm) hcase_a.1 href_u hagree,
      lexLt_of_prefix_wordLt (hwj_len.trans hu_len.symm) hcase_a.2 hagree hd_u⟩
  · by_cases hj4L : j < 4 * L
    · set k := (j - L) % L; set q_blk := (j - L) / L
      have hk_lt : k < L := Nat.mod_lt _ hL_pos
      have hj_eq : j = (q_blk + 1) * L + k := calc
        j = L + (j - L) := by omega
        _ = L + (q_blk * L + k) := by rw [← Nat.div_add_mod' (j - L) L]
        _ = (q_blk + 1) * L + k := by ring
      have hq_lt : q_blk < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hcase_bcd := word_shift_bounds_case_bcd ht (m := n - 1) (by omega) hk_lt
      dsimp only at hcase_bcd
      let wk := v.drop k ++ v.take k
      have hwk_len : wk.length = L := by
        simp only [wk, List.length_append, List.length_drop, List.length_take, hv_len]; omega
      have hagree : ∀ i (hi : i < wk.length), shiftSeq^[j] d i = wk[i] := fun i hi ↦ by
        have hiL : i < L := hwk_len ▸ hi
        rw [shiftSeq_iterate, hw₅ (i + j) (by rw [hw₅_len]; omega)]
        by_cases hik : i < L - k
        · have hget : (gammaWord5 t n)[i + j]'(by rw [hw₅_len]; omega) =
              (gammaWord5 t n)[(q_blk + 1) * L + (k + i)]'(by
                match q_blk, hq_lt with | 0, _ | 1, _ | 2, _ => rw [hw₅_len]; omega) := by
            congr 1; omega
          rw [hget, hb_mid q_blk hq_lt (k + i) (by omega)]; dsimp only [wk]
          rw [List.getElem_append_left (by simp only [List.length_drop, hv_len]; exact hik),
            List.getElem_drop]
        · have hr_lt_L : i - (L - k) < L := by omega
          have hv_eq : (gammaWord5 t n)[i + j]'(by rw [hw₅_len]; omega) =
              v[i - (L - k)]'(by rw [hv_len]; exact hr_lt_L) := by
            by_cases hq2 : q_blk < 2
            · have hq1 : q_blk + 1 < 3 := by omega
              have hidx : i + j = (q_blk + 1 + 1) * L + (i - (L - k)) := by
                rw [hj_eq, add_one_mul (q_blk + 1)]; omega
              exact (show (gammaWord5 t n)[i + j] =
                (gammaWord5 t n)[(q_blk + 1 + 1) * L + (i - (L - k))]'(by
                  match hq : q_blk + 1, hq1 with | 0, _ | 1, _ | 2, _ => rw [hw₅_len]; omega) by
                congr 1).trans (hb_mid (q_blk + 1) hq1 (i - (L - k)) hr_lt_L)
            · have hidx : i + j = 4 * L + (i - (L - k)) := by
                rw [hj_eq, show q_blk = 2 by omega]; omega
              refine (show (gammaWord5 t n)[i + j] =
                (gammaWord5 t n)[4 * L + (i - (L - k))]'(by rw [hw₅_len]; omega) by
                congr 1).trans ((hb4 (i - (L - k)) hr_lt_L).trans ?_)
              exact (wordSucc_getElem_of_lt (reflectWord u) (by rw [href_len]; omega)).symm
          rw [hv_eq]; dsimp only [wk]
          rw [List.getElem_append_right (by simp only [List.length_drop, hv_len]; omega),
            List.getElem_take]; congr 1; simp only [List.length_drop, hv_len]
      exact ⟨lexLt_of_prefix_wordLt (href_len.trans hwk_len.symm) hcase_bcd.1 href_u hagree,
        lexLt_of_prefix_wordLt (hwk_len.trans hu_len.symm) hcase_bcd.2 hagree hd_u⟩
    · have hpow4L : 2 ^ (n + 1) * t.length = 4 * L :=
        (gammaWord4_length_eq_pow t hn1).symm.trans (gammaWord4_length t n)
      set m := j - 4 * L
      have hshift_eq : shiftSeq^[j] d = shiftSeq^[m] (shiftSeq^[2 ^ (n + 1) * t.length] d) := by
        rw [hpow4L, ← Function.iterate_add_apply, show m + 4 * L = j by omega]
      have he_XA : shiftSeq^[2 ^ (n + 1) * t.length] d ∈ inSubshiftXA t n :=
        (mem_inSubshiftXA_iff t n _).mpr ⟨.reflXi, ((mem_gammaPrimeSet_iff t n d).mp hd).2⟩
      have hup_lt_d := (upperBaseSeq_lt_of_mem_gammaPrimeSet ht hn1 hd).1
      rw [hshift_eq]
      exact ⟨lt_trans (toLex_reflectSeq_lt_iff.mpr hup_lt_d)
        (reflectSeq_upperBaseSeq_lt_inSubshiftXA_shift ht hn1 he_XA m),
        lt_trans (inSubshiftXA_shift_lt_upperBaseSeq ht hn1 he_XA m) hup_lt_d⟩

/-- Every sequence in `gammaPrimeSet t n` (for `0 < M`, admissible `t`, and `n ≥ 2`) is the
quasi-greedy expansion of a base in `univoqueBases M ∩ (univoqueComponentRight M t, r_{n-1})`. -/
theorem gammaPrimeSet_subset_image_quasiGreedyExp {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) {n : ℕ} (hn : 2 ≤ n) :
    gammaPrimeSet t n ⊆ quasiGreedyExp M ''
      (univoqueBases M ∩ Set.Ioo (univoqueComponentRight M t) (upperBase M t (n - 1))) := by
  intro d hd; have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hshift := gammaPrimeSet_shift_bounds ht hn hd
  have hd_inf : IsInfiniteSeq d := by
    rw [isInfiniteSeq_iff]; right; intro N; by_contra! hzero
    have hshift_zero : shiftSeq^[N + 1] d = 0 := funext fun k ↦ by
      rw [shiftSeq_iterate, Pi.zero_apply]; exact hzero (k + (N + 1)) (by omega)
    have hlt := (hshift (N + 1) (by omega)).1; rw [hshift_zero] at hlt
    obtain ⟨k, _, hk⟩ := lexLt_iff.mp hlt; exact not_lt_of_ge (Fin.zero_le _) hk
  obtain ⟨p, hp_Icc, hp_lex⟩ := (bijOn_quasiGreedyExp hM).2.2
    (isQuasiGreedySeq_iff.mpr ⟨hd_inf, fun k _ ↦ (hshift (k + 1) (Nat.succ_pos k)).2.le⟩)
  have hp_eq : quasiGreedyExp M p = d := toLex.injective hp_lex
  have hq0_Ioc := univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht)
  have hr_Ioc := univoqueBases_subset_Ioc M (upperBase_mem_univoqueBases hM ht hnm1)
  have hp_gt : univoqueComponentRight M t < p := by
    rw [← (strictMonoOn_toLex_quasiGreedyExp hM).lt_iff_lt ⟨hq0_Ioc.1.le, hq0_Ioc.2⟩ hp_Icc,
      univoqueComponentRight_quasiGreedyExp hM ht, hp_eq]
    exact (upperBaseSeq_lt_of_mem_gammaPrimeSet ht hn1 hd).2
  have hp_lt : p < upperBase M t (n - 1) := by
    rw [← (strictMonoOn_toLex_quasiGreedyExp hM).lt_iff_lt hp_Icc ⟨hr_Ioc.1.le, hr_Ioc.2⟩,
      upperBase_quasiGreedyExp hM ht hnm1, hp_eq]
    exact lt_upperBaseSeq_of_mem_gammaPrimeSet ht hn1 hd
  exact ⟨p, ⟨(mem_univoqueBases_iff_shift hM (lt_trans hq0_Ioc.1 hp_gt)
    (lt_trans hp_lt (upperBase_lt_add_one hM ht hnm1))).mpr (hp_eq.symm ▸ hshift), hp_gt, hp_lt⟩,
    hp_eq⟩

/-- For `0 < M`, every admissible block `t`, and every `r ∈ (univoqueComponentRight M t, M + 1]`,
the local univoque base set `univoqueBases M ∩ (univoqueComponentRight M t, r)` has strictly
positive Hausdorff dimension. -/
theorem lemma37_dimH_univoqueBases_component_pos {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {r : ℝ} (hr_gt : univoqueComponentRight M t < r) (hr_le : r ≤ (M : ℝ) + 1) :
    0 < dimH (univoqueBases M ∩ Set.Ioo (univoqueComponentRight M t) r) := by
  set q₀ := univoqueComponentRight M t
  set r' := min r ((q₀ + ((M : ℝ) + 1)) / 2)
  have hr'_gt : q₀ < r' := lt_min hr_gt (by linarith [univoqueComponentRight_lt_add_one hM ht])
  have hr'_lt : r' < (M : ℝ) + 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [univoqueComponentRight_lt_add_one hM ht])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_upperBase hM ht).eventually (gt_mem_nhds hr'_gt))
  set n := max 2 (N₀ + 1)
  let w_full := gammaWord4 t n ++ reflectWord (gtmPrefix t n)
  have hmem_proj : ∀ α : ℕ → Fin 2,
      piBase ((M : ℝ) + 1) (prependWord w_full (embedSubshiftSeq t n α)) ∈
        piBase ((M : ℝ) + 1) '' (quasiGreedyExp M '' (univoqueBases M ∩ Set.Ioo q₀ r')) := by
    intro α; refine ⟨_, ?_, rfl⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := gammaPrimeSet_subset_image_quasiGreedyExp hM ht
      (le_max_left 2 (N₀ + 1)) ((mem_gammaPrimeSet_iff_prependWord t (by omega) _).mpr
        ⟨prependWord (reflectWord (gtmPrefix t n)) (embedSubshiftSeq t n α),
          prependWord_reflect_embedSubshiftSeq_mem_inSubshiftXAFrom ht.ne_nil n α,
          prependWord_append (gammaWord4 t n) _ _⟩)
    exact ⟨p, ⟨hp_mem.1, hp_mem.2.1, hp_mem.2.2.trans (hN₀ (n - 1) (by omega))⟩, hp_eq⟩
  have h36 := lemma36_dimH_univoqueBases_Ioo_ge hM ⟨univoqueComponentRight_mem_univoqueBases hM ht,
    ne_of_lt (univoqueComponentRight_lt_add_one hM ht)⟩ ⟨hr'_gt, hr'_lt⟩
  exact lt_of_lt_of_le (pos_ofReal_neg_log_two_div_log_subshiftIFS_ratio hM ht n)
    ((le_dimH_of_prependWord_embedSubshiftSeq hM ht n w_full hmem_proj).trans (h36.trans
      (dimH_mono fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_left _ _)⟩)))

end Lemma37

section Theorem11

/-- For `0 < M` and `q ∈ (1, M + 1]`, `q ∈ univoqueBases M` if and only if
`0 < dimH (univoqueBases M ∩ (q, r))` for every `r ∈ (q, M + 1]`. -/
theorem theorem11_i_iff_iii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    q ∈ univoqueBases M ↔
      ∀ r ∈ Set.Ioc q ((M : ℝ) + 1), 0 < dimH (univoqueBases M ∩ Set.Ioo q r) := by
  constructor
  · intro hq_univ r hr
    obtain ⟨t, ht, ht_mem⟩ := exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM
      hq_univ (lt_of_lt_of_le hr.1 hr.2) hr.1
    exact lt_of_lt_of_le
      (lemma37_dimH_univoqueBases_component_pos hM ht.isAdmissibleBlock ht_mem.2 hr.2)
      (dimH_mono fun x hx ↦ ⟨hx.1, lt_trans ht_mem.1 hx.2.1, hx.2.2⟩)
  · intro hpos
    have hdisj : ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
        (∀ x ∈ univoqueBases M, x ∉ Set.Ioo q r) → False := fun r hr hno ↦ by
      have hempty : univoqueBases M ∩ Set.Ioo q r = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hno x hx.1 hx.2
      have h0 := hpos r hr; rw [hempty, dimH_empty] at h0; exact lt_irrefl 0 h0
    by_contra hq_not
    have hdecomp : q < komornikLoretiConst M ∨ ∃ t, IsComponentBlock t ∧
        q ∈ Set.Ico (univoqueComponentLeft M t) (univoqueComponentRight M t) := by
      by_cases hq_cl : q ∈ closure (univoqueBases M)
      · have hq_diff : q ∈ closure (univoqueBases M) \ univoqueBases M := ⟨hq_cl, hq_not⟩
        rw [closure_univoqueBases_diff_eq_range_univoqueComponentLeft hM] at hq_diff
        obtain ⟨⟨t, ht⟩, rfl⟩ := hq_diff
        exact Or.inr ⟨t, ht, le_rfl, univoqueComponentLeft_lt_univoqueComponentRight hM
          ht.isAdmissibleBlock⟩
      · have hq_compl : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1) \ closure (univoqueBases M) := ⟨hq, hq_cl⟩
        rw [Ioc_diff_closure_univoqueBases_eq hM] at hq_compl
        rcases hq_compl with hq_kl | hq_comp
        · exact Or.inl hq_kl.2
        · simp only [Set.mem_iUnion] at hq_comp
          obtain ⟨t, ht, hq_Ioo⟩ := hq_comp
          exact Or.inr ⟨t, ht, hq_Ioo.1.le, hq_Ioo.2⟩
    rcases hdecomp with hq_kl | ⟨t, ht, hq_Ico⟩
    · exact hdisj (komornikLoretiConst M) ⟨hq_kl, (komornikLoretiConst_lt_add_one hM).le⟩
        fun x hx_u hx_Ioo ↦
          not_lt_of_ge (komornikLoretiConst_le_of_mem_univoqueBases hM hx_u) hx_Ioo.2
    · exact hdisj (univoqueComponentRight M t)
        ⟨hq_Ico.2, (univoqueComponentRight_lt_add_one hM ht.isAdmissibleBlock).le⟩
        fun x hx_u hx_Ioo ↦ not_isShiftBoundedBase_of_mem_Ioo_component hM ht.isAdmissibleBlock
          ⟨lt_of_le_of_lt hq_Ico.1 hx_Ioo.1, hx_Ioo.2⟩
          (mem_univoqueBases_subset_isShiftBoundedBase hM hx_u)

end Theorem11

end Papers.arxiv_1606_03791
