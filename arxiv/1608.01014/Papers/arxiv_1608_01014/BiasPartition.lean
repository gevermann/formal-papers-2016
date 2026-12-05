module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr topology and
   difference sets for some abelian groups", arXiv:1608.01014v5
   (Bohr_and_recurrence_revision2_Nov17.tex), https://arxiv.org/abs/1608.01014. Original paper
   copyright (c) 2016–2017 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1608_01014.GroupModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bias Patterns and $(C, F)$ Sumset Construction for $G_2$ and $G_p$

Formalization of the $(C, F)$ sumset families and bias-pattern machinery in Sections 4.2 and 5.3
of `Bohr_and_recurrence_revision2_Nov17.tex`:

- **Section 4.2 ($p = 2$)**: `baseC2` ($C(0, n; k)$, Definition 4.6), Lemma 4.7 (`lem_uShift`),
  Lemma 4.8 (`lem_baseDisjoint`), `iterC2` ($C(m, n; k)$, Definition 4.10), Lemma 4.12
  (`lem_uniqueness`), Corollary 4.13 (`cor_uniqueness`), Observation 4.15 (`obs_cRestriction`),
  `sumIterC2`, Lemma 4.16 (`lem_cShift`), and Lemma 4.17 (`lem_cPlusU`).
- **Section 5.3 (general prime $p$)**: translation orbits of proper nonempty subsets of
  $\mathbb{F}_p$ (`ProperNonemptySet`, `equivariantFinsetClass`), bias sets `biasSetP`
  ($\mathrm{Bias}_n(S, k)$), Lemma 5.7 (`lem_biasBase`), `baseCp` ($C(0, n; k)$, Definition 5.8),
  Lemma 5.9 (`lem_cpDisjoint`), `iterCp` ($C(m, n; k)$, Definition 5.11), Lemma 5.12
  (`lem_pShift`), Corollary 5.13 (`cor_pSumset`), `sumIterCp`, and Lemma 5.15 (`lem_pCshift`).

## Main declarations

- **Section 4.2 ($p = 2$)**: `Papers.arxiv_1608_01014.baseC2`, `Papers.arxiv_1608_01014.lem_uShift`,
  `Papers.arxiv_1608_01014.lem_baseDisjoint`, `Papers.arxiv_1608_01014.iterC2`,
  `Papers.arxiv_1608_01014.lem_uniqueness`, `Papers.arxiv_1608_01014.cor_uniqueness`,
  `Papers.arxiv_1608_01014.obs_cRestriction`, `Papers.arxiv_1608_01014.sumIterC2`,
  `Papers.arxiv_1608_01014.lem_cShift`, `Papers.arxiv_1608_01014.lem_cPlusU`.
- **Section 5.3 (general prime $p$)**: `Papers.arxiv_1608_01014.ProperNonemptySet`,
  `Papers.arxiv_1608_01014.equivariantFinsetClass`, `Papers.arxiv_1608_01014.biasSetP`,
  `Papers.arxiv_1608_01014.lem_biasBase_shift`, `Papers.arxiv_1608_01014.lem_biasBase_disjoint`,
  `Papers.arxiv_1608_01014.baseCp`, `Papers.arxiv_1608_01014.lem_cpDisjoint`,
  `Papers.arxiv_1608_01014.iterCp`, `Papers.arxiv_1608_01014.lem_pShift`,
  `Papers.arxiv_1608_01014.cor_pSumset`, `Papers.arxiv_1608_01014.sumIterCp`,
  `Papers.arxiv_1608_01014.lem_pCshift`.

## Source correspondence

- Definition 4.6, Lemmas 4.7–4.8, Definition 4.10, Lemma 4.12, Corollary 4.13, Observation 4.15,
  Lemmas 4.16–4.17: `baseC2`, `lem_uShift`, `lem_baseDisjoint`, `iterC2`, `lem_uniqueness`,
  `cor_uniqueness`, `obs_cRestriction`, `sumIterC2`, `lem_cShift`, `lem_cPlusU`.
- Section 5.3, Lemma 5.7, Definition 5.8, Lemma 5.9, Definition 5.11, Lemma 5.12, Corollary 5.13,
  Lemma 5.15: `ProperNonemptySet`, `equivariantFinsetClass`, `biasSetP`, `lem_biasBase_shift`,
  `lem_biasBase_disjoint`, `baseCp`, `lem_cpDisjoint`, `iterCp`, `lem_pShift`, `cor_pSumset`,
  `sumIterCp`, `lem_pCshift`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open scoped Pointwise

/-! ### Helper lemmas for cylinder content under shifts and Hamming perturbations -/

lemma cylContent_add_constFn_preimage {p n : ℕ} {g : Gp p} (_hg : g ∈ gpLevel p n) (x y : ZMod p) :
    cylContent n (((g + constFn p y : Gp p) : CantorSpace → ZMod p) ⁻¹' {x}) =
      cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x - y}) := by
  have hpre : ((g + constFn p y : Gp p) : CantorSpace → ZMod p) ⁻¹' {x} =
      (g : CantorSpace → ZMod p) ⁻¹' {x - y} := by
    ext ω
    simp [eq_sub_iff_add_eq]
  rw [hpre]

lemma cylContent_preimage_add_hammingBall_ge {p n k : ℕ} {g u : Gp p} (hg : g ∈ gpLevel p n)
    (hu : u ∈ hammingBall p n k) (x : ZMod p) :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) ≤
      cylContent n (((g + u : Gp p) : CantorSpace → ZMod p) ⁻¹' {x}) + k := by
  classical
  have hgu : g + u ∈ gpLevel p n := (gpLevel p n).add_mem hg hu.1
  rw [cylContent_preimage_singleton_eq hg x, cylContent_preimage_singleton_eq hgu x]
  let D : Finset (CantorPrefix n) :=
    Finset.univ.filter fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨u, hu.1⟩ τ ≠ 0
  have hD : D.card ≤ k := by
    simpa [D, cylContent_preimage_ne_eq hu.1 0] using hu.2
  have hsub :
      Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ = x) ⊆
        Finset.univ.filter
          (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g + u, hgu⟩ τ = x) ∪ D := by
    intro τ hτ
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hτ ⊢
    by_cases hu0 : gpLevelFinEquiv p n ⟨u, hu.1⟩ τ = 0
    · left
      have hadd : gpLevelFinEquiv p n ⟨g + u, hgu⟩ τ =
          gpLevelFinEquiv p n ⟨g, hg⟩ τ + gpLevelFinEquiv p n ⟨u, hu.1⟩ τ := rfl
      rw [hadd, hu0, add_zero, hτ]
    · right; exact hu0
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left hD _)

lemma cylContent_preimage_add_hammingBall_le {p n k : ℕ} {g u : Gp p} (hg : g ∈ gpLevel p n)
    (hu : u ∈ hammingBall p n k) (x : ZMod p) :
    cylContent n (((g + u : Gp p) : CantorSpace → ZMod p) ⁻¹' {x}) ≤
      cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) + k := by
  have hneg : -u ∈ hammingBall p n k := by
    simpa [neg_one_smul] using smul_mem_hammingBall (-1 : ZMod p) hu
  have h := cylContent_preimage_add_hammingBall_ge ((gpLevel p n).add_mem hg hu.1) hneg x
  simpa [add_neg_cancel_right] using h

private lemma ncard_add_of_injOn {G : Type*} [AddCommGroup G] {F C : Set G}
    (hinj : ∀ g ∈ F, ∀ g' ∈ F, ∀ h ∈ C, ∀ h' ∈ C, g + h = g' + h' → g = g' ∧ h = h') :
    (F + C).ncard = F.ncard * C.ncard := by
  have himg : (fun p : G × G ↦ p.1 + p.2) '' (F ×ˢ C) = F + C := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_add]
    exact ⟨by rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩,
      by rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩⟩
  have hInjOn : Set.InjOn (fun p : G × G ↦ p.1 + p.2) (F ×ˢ C) := by
    rintro ⟨g, h⟩ ⟨hg, hh⟩ ⟨g', h'⟩ ⟨hg', hh'⟩ heq
    obtain ⟨rfl, rfl⟩ := hinj g hg g' hg' h hh h' hh' heq
    rfl
  rw [← himg, Set.InjOn.ncard_image hInjOn, Set.ncard_prod]

/-! ### Section 4.2: The $p = 2$ $(C, F)$ sumset construction -/

/-- **Definition 4.6**: $C(0, n; k) = \{g \in G_2^{(n)} : \|g\|_0 \ge \frac{1}{2} + k 2^{-n}\}$. -/
def baseC2 (n k : ℕ) : Set (Gp 2) :=
  {g : Gp 2 | g ∈ gpLevel 2 n ∧
    (2 ^ n : ℝ) / 2 + (k : ℝ) ≤ cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0})}

lemma baseC2_def (n k : ℕ) :
    baseC2 n k =
      {g : Gp 2 | g ∈ gpLevel 2 n ∧
        (2 ^ n : ℝ) / 2 + (k : ℝ) ≤ cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0})} := rfl

@[simp, grind =]
lemma mem_baseC2_iff (n k : ℕ) (g : Gp 2) :
    g ∈ baseC2 n k ↔
      g ∈ gpLevel 2 n ∧
        (2 ^ n : ℝ) / 2 + (k : ℝ) ≤ cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0}) := Iff.rfl

lemma mem_baseC2_iff_nat (n k : ℕ) (g : Gp 2) :
    g ∈ baseC2 n k ↔
      g ∈ gpLevel 2 n ∧
        2 ^ n + 2 * k ≤ 2 * cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0}) := by
  rw [mem_baseC2_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h2 : ((2 ^ n + 2 * k : ℕ) : ℝ) ≤
        ((2 * cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0}) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2
  · intro h
    have hR : ((2 ^ n + 2 * k : ℕ) : ℝ) ≤
        ((2 * cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0}) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith

lemma baseC2_subset_gpLevel (n k : ℕ) : baseC2 n k ⊆ (gpLevel 2 n : Set (Gp 2)) :=
  fun _ hg ↦ hg.1

lemma zero_mem_baseC2_iff (n k : ℕ) : (0 : Gp 2) ∈ baseC2 n k ↔ 2 * k ≤ 2 ^ n := by
  rw [mem_baseC2_iff_nat]
  have hpre : ((0 : Gp 2) : CantorSpace → ZMod 2) ⁻¹' {0} = Set.univ := by ext ω; simp
  rw [hpre, cylContent_univ]
  simp only [(gpLevel 2 n).zero_mem, true_and]
  omega

/-- **Lemma 4.7**: for $n, k, k' \in \mathbb{N} \cup \{0\}$ with $k' \le k$,
(i) $U(n, k') + C(0, n; k) \subseteq C(0, n; k - k')$, and
(ii) $C(0, n; k) \subseteq C(0, n; k')$. -/
theorem lem_uShift {n k k' : ℕ} (hkk' : k' ≤ k) :
    hammingBall 2 n k' + baseC2 n k ⊆ baseC2 n (k - k') ∧ baseC2 n k ⊆ baseC2 n k' := by
  constructor
  · rintro _ ⟨u, hu, g, hg, rfl⟩
    rw [mem_baseC2_iff_nat] at hg ⊢
    refine ⟨(gpLevel 2 n).add_mem hu.1 hg.1, ?_⟩
    have hge := cylContent_preimage_add_hammingBall_ge hg.1 hu 0
    change 2 ^ n + 2 * (k - k') ≤ 2 * cylContent n (((u + g : Gp 2) : CantorSpace → ZMod 2) ⁻¹' {0})
    rw [add_comm u g]
    omega
  · intro g hg
    rw [mem_baseC2_iff_nat] at hg ⊢
    exact ⟨hg.1, by omega⟩

/-- **Lemma 4.8**: if $k, k' \ge 0$ and $k + k' > 0$, then
$(C(0, n; k) + \mathbf{1}) \cap C(0, n; k') = \varnothing$. -/
theorem lem_baseDisjoint {n k k' : ℕ} (hpos : 0 < k + k') :
    Disjoint (constOne 2 +ᵥ baseC2 n k) (baseC2 n k') := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, rfl⟩ hg'
  rw [mem_baseC2_iff_nat] at hg hg'
  dsimp only at hg'
  have hvadd : constOne 2 +ᵥ g = g + constFn 2 1 := by simp [vadd_eq_add, constOne_def, add_comm]
  rw [hvadd] at hg'
  have hshift := cylContent_add_constFn_preimage hg.1 0 1
  have hcompl := cylContent_preimage_compl hg.1 ({0} : Set (ZMod 2))
  have h01 : ({0} : Set (ZMod 2))ᶜ = {(0 - 1 : ZMod 2)} := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; revert z; decide
  rw [h01, ← hshift] at hcompl
  omega

/-- **Definition 4.10**: for $m \le n$ and $k \in \mathbb{N} \cup \{0\}$, $C(m, n; k)$ consists of
all $g \in G_2^{(n)}$ with $g_\tau \in C(0, n - m; k)$ for all $\tau \in \Omega_m$. -/
def iterC2 (m n k : ℕ) : Set (Gp 2) :=
  {g : Gp 2 | g ∈ gpLevel 2 n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseC2 (n - m) k}

lemma iterC2_def (m n k : ℕ) :
    iterC2 m n k =
      {g : Gp 2 | g ∈ gpLevel 2 n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseC2 (n - m) k} :=
  rfl

@[simp, grind =]
lemma mem_iterC2_iff (m n k : ℕ) (g : Gp 2) :
    g ∈ iterC2 m n k ↔
      g ∈ gpLevel 2 n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseC2 (n - m) k := Iff.rfl

lemma iterC2_subset_gpLevel (m n k : ℕ) : iterC2 m n k ⊆ (gpLevel 2 n : Set (Gp 2)) :=
  fun _ hg ↦ hg.1

lemma iterC2_zero (n k : ℕ) : iterC2 0 n k = baseC2 n k := by
  ext g
  simp only [mem_iterC2_iff, Nat.sub_zero]
  constructor
  · intro h
    have h0 := h.2 Fin.elim0
    have hres : restrictCyl (Fin.elim0 : CantorPrefix 0) g = g := by ext ω; simp
    rwa [hres] at h0
  · intro h
    refine ⟨h.1, fun τ ↦ ?_⟩
    have hres : restrictCyl τ g = g := by ext ω; simp
    rwa [hres]

lemma zero_mem_iterC2_of_le {m n k : ℕ} (hk : 2 * k ≤ 2 ^ (n - m)) :
    (0 : Gp 2) ∈ iterC2 m n k := by
  refine ⟨(gpLevel 2 n).zero_mem, fun τ ↦ ?_⟩
  rw [map_zero, zero_mem_baseC2_iff]
  exact hk

/-- **Lemma 4.12**: for $m \le n$, $k > 0$, $g, g' \in G_2^{(m)}$, and $h, h' \in C(m, n; k)$,
if $g + h = g' + h'$ then $g = g'$ and $h = h'$. -/
theorem lem_uniqueness {m n k : ℕ} (hk : 0 < k) {g g' h h' : Gp 2}
    (hg : g ∈ gpLevel 2 m) (hg' : g' ∈ gpLevel 2 m)
    (hh : h ∈ iterC2 m n k) (hh' : h' ∈ iterC2 m n k) (heq : g + h = g' + h') :
    g = g' ∧ h = h' := by
  have hsub : g - g' = h' - h := sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm g' h'))
  have hg_sub : g - g' ∈ gpLevel 2 m := (gpLevel 2 m).sub_mem hg hg'
  have hzero : ∀ τ : CantorPrefix m, gpLevelFinEquiv 2 m ⟨g - g', hg_sub⟩ τ = 0 := by
    intro τ
    by_contra hne
    have h1 : gpLevelFinEquiv 2 m ⟨g - g', hg_sub⟩ τ = 1 :=
      (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ hne
    have hres_eq : restrictCyl τ (g - g') = constOne 2 := by
      rw [restrictCyl_gpLevel_eq_constFn τ hg_sub, h1, constOne_def]
    have hres_h : restrictCyl τ h' = constOne 2 +ᵥ restrictCyl τ h := by
      have hmap := congrArg (restrictCyl τ) hsub
      rw [hres_eq, map_sub] at hmap
      simp only [vadd_eq_add]
      exact eq_add_of_sub_eq hmap.symm
    have hmem1 : restrictCyl τ h' ∈ constOne 2 +ᵥ baseC2 (n - m) k :=
      hres_h ▸ Set.mem_vadd_set.mpr ⟨restrictCyl τ h, hh.2 τ, rfl⟩
    exact Set.disjoint_left.mp (lem_baseDisjoint (n := n - m) (k := k) (k' := k) (by omega))
      hmem1 (hh'.2 τ)
  have hgg' : g - g' = 0 := by
    have hfun : gpLevelFinEquiv 2 m ⟨g - g', hg_sub⟩ = 0 := funext hzero
    exact congrArg Subtype.val ((gpLevelFinEquiv 2 m).injective (hfun.trans (map_zero _).symm))
  have h1 : g = g' := sub_eq_zero.mp hgg'
  subst h1
  exact ⟨rfl, add_left_cancel heq⟩

/-- **Corollary 4.13**: for $m \le n$, $k > 0$, and $F \subseteq G_2^{(m)}$,
$|F + C(m, n; k)| = |F| \cdot |C(m, n; k)|$. -/
theorem cor_uniqueness {m n k : ℕ} (hk : 0 < k) {F : Set (Gp 2)}
    (hF : F ⊆ (gpLevel 2 m : Set (Gp 2))) :
    (F + iterC2 m n k).ncard = F.ncard * (iterC2 m n k).ncard :=
  ncard_add_of_injOn fun _ hg _ hg' _ hh _ hh' heq ↦
    lem_uniqueness hk (hF hg) (hF hg') hh hh' heq

/-- **Observation 4.15**: if $r \le m \le n$, $g \in C(m, n; k)$, and $\tau \in \Omega_r$, then
$g_\tau \in C(m - r, n - r; k)$. -/
theorem obs_cRestriction {r m n k : ℕ} (hrm : r ≤ m) (hmn : m ≤ n) {g : Gp 2}
    (hg : g ∈ iterC2 m n k) (τ : CantorPrefix r) :
    restrictCyl τ g ∈ iterC2 (m - r) (n - r) k := by
  refine ⟨restrictCyl_mem_gpLevel τ hg.1, fun σ ↦ ?_⟩
  have hsub : n - r - (m - r) = n - m := by omega
  have hadd : r + (m - r) = m := Nat.add_sub_cancel' hrm
  let ρ : CantorPrefix m := (concatFin τ σ) ∘ Fin.cast hadd.symm
  have hres : restrictCyl σ (restrictCyl τ g) = restrictCyl ρ g := by
    rw [restrictCyl_concatFin]
    ext ω
    simp only [restrictCyl_apply]
    apply congrArg (g : CantorSpace → ZMod 2)
    funext i
    by_cases hi : i < r + (m - r)
    · have him : i < m := hadd ▸ hi
      rw [concatPrefix_lt _ _ hi, concatPrefix_lt _ _ him]
      rfl
    · have hge1 : r + (m - r) ≤ i := Nat.le_of_not_lt hi
      have hge2 : m ≤ i := hadd ▸ hge1
      rw [concatPrefix_ge _ _ hge1, concatPrefix_ge _ _ hge2, hadd]
  rw [hres, hsub]
  exact hg.2 ρ

lemma iterC2_anti_radius {m n k k' : ℕ} (hkk' : k' ≤ k) :
    iterC2 m n k ⊆ iterC2 m n k' :=
  fun _ hg ↦ ⟨hg.1, fun τ ↦ (lem_uShift hkk').2 (hg.2 τ)⟩

/-- **Lemma 4.17**: for $m \le n$ and $k' \le k$,
(i) $C(m, n; k) + U(n, k') \subseteq C(m, n; k - k')$, and
(ii) $C(m, n; k) \subseteq C(m, n; k')$. -/
theorem lem_cPlusU {m n k k' : ℕ} (hmn : m ≤ n) (hkk' : k' ≤ k) :
    iterC2 m n k + hammingBall 2 n k' ⊆ iterC2 m n (k - k') ∧ iterC2 m n k ⊆ iterC2 m n k' := by
  refine ⟨?_, iterC2_anti_radius hkk'⟩
  rintro _ ⟨h, hh, u, hu, rfl⟩
  refine ⟨(gpLevel 2 n).add_mem hh.1 hu.1, fun τ ↦ ?_⟩
  rw [map_add, add_comm]
  exact (lem_uShift hkk').1
    (Set.mem_add.mpr ⟨restrictCyl τ u, restrictCyl_mem_hammingBall τ hu hmn,
      restrictCyl τ h, hh.2 τ, rfl⟩)

/-- Finite sumset $\sum_{i=1}^l C(n_{i-1}, n_i; k_i)$ in $G_2$ (with $n_0 = 0$). -/
def sumIterC2 (n k : ℕ → ℕ) : ℕ → Set (Gp 2)
  | 0 => {0}
  | l + 1 => sumIterC2 n k l + iterC2 (n l) (n (l + 1)) (k (l + 1))

@[simp]
lemma sumIterC2_zero (n k : ℕ → ℕ) : sumIterC2 n k 0 = {0} := rfl

lemma sumIterC2_succ (n k : ℕ → ℕ) (l : ℕ) :
    sumIterC2 n k (l + 1) = sumIterC2 n k l + iterC2 (n l) (n (l + 1)) (k (l + 1)) := rfl

lemma sumIterC2_one {n k : ℕ → ℕ} (hn0 : n 0 = 0) :
    sumIterC2 n k 1 = baseC2 (n 1) (k 1) := by
  rw [sumIterC2_succ, sumIterC2_zero, hn0, iterC2_zero]
  ext g; simp

lemma sumIterC2_subset_gpLevel {n k : ℕ → ℕ} (hmono : Monotone n) :
    ∀ l : ℕ, sumIterC2 n k l ⊆ (gpLevel 2 (n l) : Set (Gp 2))
  | 0 => by
    intro g hg
    rw [sumIterC2_zero, Set.mem_singleton_iff] at hg
    exact hg ▸ (gpLevel 2 (n 0)).zero_mem
  | l + 1 => by
    rintro _ ⟨a, ha, c, hc, rfl⟩
    exact (gpLevel 2 (n (l + 1))).add_mem
      (gpLevel_mono (hmono (Nat.le_succ l)) (sumIterC2_subset_gpLevel hmono l ha)) hc.1

lemma sumIterC2_anti_radius {n k k' : ℕ → ℕ} (hkk' : ∀ i, 1 ≤ i → k' i ≤ k i) :
    ∀ l : ℕ, sumIterC2 n k l ⊆ sumIterC2 n k' l
  | 0 => Set.Subset.rfl
  | l + 1 =>
    Set.add_subset_add (sumIterC2_anti_radius hkk' l)
      (iterC2_anti_radius (hkk' (l + 1) (Nat.succ_pos l)))

lemma sumIterC2_subset_succ {n k : ℕ → ℕ} {l : ℕ}
    (hk : 2 * k (l + 1) ≤ 2 ^ (n (l + 1) - n l)) :
    sumIterC2 n k l ⊆ sumIterC2 n k (l + 1) := by
  intro a ha
  exact Set.mem_add.mpr ⟨a, ha, 0, zero_mem_iterC2_of_le hk, add_zero a⟩

lemma sumIterC2_mono_level {n k : ℕ → ℕ}
    (hk : ∀ l, 2 * k (l + 1) ≤ 2 ^ (n (l + 1) - n l)) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    sumIterC2 n k l₁ ⊆ sumIterC2 n k l₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans (sumIterC2_subset_succ (hk m))

/-- **Lemma 4.16**: for $0 = n_0 < n_1 < \dots < n_l$ and $k_i, k'_i > 0$ ($1 \le i \le l$,
$l \ge 1$), if $A = \sum_{i=1}^l C(n_{i-1}, n_i; k_i)$ and
$A' = \sum_{i=1}^l C(n_{i-1}, n_i; k'_i)$, then $(A + \mathbf{1}) \cap A' = \varnothing$. -/
theorem lem_cShift {n k k' : ℕ → ℕ} (hn0 : n 0 = 0) (hmono : Monotone n) :
    ∀ {l : ℕ}, 1 ≤ l →
      (∀ i, 1 ≤ i → i ≤ l → 0 < k i ∧ 0 < k' i) →
      Disjoint (constOne 2 +ᵥ sumIterC2 n k l) (sumIterC2 n k' l)
  | 0, hl, _ => by omega
  | 1, _, hk => by
    rw [sumIterC2_one hn0, sumIterC2_one hn0]
    have h1 := hk 1 le_rfl le_rfl
    exact lem_baseDisjoint (by omega)
  | l + 2, _, hk => by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨g, hg, c, hc, rfl⟩, rfl⟩ ⟨g', hg', c', hc', heq⟩
    let kmin : ℕ := min (k (l + 2)) (k' (l + 2))
    have hkmin_pos : 0 < kmin :=
      lt_min (hk (l + 2) (by omega) le_rfl).1 (hk (l + 2) (by omega) le_rfl).2
    have hg_lvl : constOne 2 + g ∈ gpLevel 2 (n (l + 1)) :=
      (gpLevel 2 (n (l + 1))).add_mem (constOne_mem_gpLevel 2 _)
        (sumIterC2_subset_gpLevel hmono (l + 1) hg)
    have hg'_lvl : g' ∈ gpLevel 2 (n (l + 1)) := sumIterC2_subset_gpLevel hmono (l + 1) hg'
    have hc_min : c ∈ iterC2 (n (l + 1)) (n (l + 2)) kmin :=
      iterC2_anti_radius (min_le_left _ _) hc
    have hc'_min : c' ∈ iterC2 (n (l + 1)) (n (l + 2)) kmin :=
      iterC2_anti_radius (min_le_right _ _) hc'
    have heq' : (constOne 2 + g) + c = g' + c' := by
      have h1 : g' + c' = constOne 2 +ᵥ (g + c) := heq
      rw [vadd_eq_add] at h1
      rw [h1, add_assoc]
    obtain ⟨hgg', _⟩ := lem_uniqueness hkmin_pos hg_lvl hg'_lvl hc_min hc'_min heq'
    have hih := lem_cShift hn0 hmono (l := l + 1) (by omega)
      (fun i hi1 hil ↦ hk i hi1 (by omega))
    exact Set.disjoint_left.mp hih ⟨g, hg, hgg'⟩ hg'

/-- Adding a Hamming ball $U(n_j, k'_j)$ ($1 \le j \le l$) shifts the $j$-th summand of
`sumIterC2` by $k'_j$. -/
theorem sumIterC2_add_hammingBall_subset {n k k' : ℕ → ℕ} (hmono : Monotone n)
    (hkk' : ∀ i, 1 ≤ i → k' i ≤ k i) {l j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    sumIterC2 n k l + hammingBall 2 (n j) (k' j) ⊆
      sumIterC2 n (fun i ↦ k i - k' i) l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_lt_of_le hjl with rfl | hlt
    · rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, u, hu, rfl⟩
      have ha' : a ∈ sumIterC2 n (fun i ↦ k i - k' i) l :=
        sumIterC2_anti_radius (fun i _ ↦ Nat.sub_le (k i) (k' i)) l ha
      have hcu : c + u ∈ iterC2 (n l) (n (l + 1)) (k (l + 1) - k' (l + 1)) :=
        (lem_cPlusU (hmono (Nat.le_succ l)) (hkk' (l + 1) (Nat.succ_pos l))).1
          (Set.mem_add.mpr ⟨c, hc, u, hu, rfl⟩)
      exact Set.mem_add.mpr ⟨a, ha', c + u, hcu, by dsimp only; abel⟩
    · rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, u, hu, rfl⟩
      have hau : a + u ∈ sumIterC2 n (fun i ↦ k i - k' i) l :=
        ih (Nat.lt_succ_iff.mp hlt) (Set.mem_add.mpr ⟨a, ha, u, hu, rfl⟩)
      have hc' : c ∈ iterC2 (n l) (n (l + 1)) (k (l + 1) - k' (l + 1)) :=
        iterC2_anti_radius (Nat.sub_le _ _) hc
      exact Set.mem_add.mpr ⟨a + u, hau, c, hc', by dsimp only; abel⟩

/-! ### Section 5.3: Translation orbits of proper nonempty subsets of $\mathbb{F}_p$ -/

/-- The type $\mathcal{S}$ of nonempty proper finite subsets of $\mathbb{Z}/p\mathbb{Z}$. -/
def ProperNonemptySet (p : ℕ) : Type :=
  {S : Finset (ZMod p) // S.Nonempty ∧ (S : Set (ZMod p)) ≠ Set.univ}

@[ext]
lemma properNonemptySet_ext {p : ℕ} {S₁ S₂ : ProperNonemptySet p} (h : S₁.1 = S₂.1) :
    S₁ = S₂ := Subtype.ext h

lemma properNonemptySet_nonempty {p : ℕ} (S : ProperNonemptySet p) : S.1.Nonempty := S.2.1

lemma properNonemptySet_ne_univ {p : ℕ} [NeZero p] (S : ProperNonemptySet p) :
    S.1 ≠ Finset.univ :=
  Finset.coe_eq_univ.not.mp S.2.2

instance instVAddProperNonemptySet (p : ℕ) : VAdd (ZMod p) (ProperNonemptySet p) where
  vadd x S := ⟨x +ᵥ S.1, S.2.1.vadd_finset, fun h ↦ S.2.2 <| by
    have h' := congrArg ((-x) +ᵥ ·) h
    simpa [Finset.coe_vadd_finset, vadd_vadd] using h'⟩

@[simp, grind =]
lemma coe_vadd_properNonemptySet {p : ℕ} (x : ZMod p) (S : ProperNonemptySet p) :
    (x +ᵥ S).1 = x +ᵥ S.1 := rfl

instance instAddActionProperNonemptySet (p : ℕ) :
    AddAction (ZMod p) (ProperNonemptySet p) where
  zero_vadd S := properNonemptySet_ext (zero_vadd (ZMod p) S.1)
  add_vadd x y S := properNonemptySet_ext (add_vadd x y S.1)

/-- Translation action of $\mathbb{Z}/p\mathbb{Z}$ on `ProperNonemptySet p` is free when `p`
is prime (Section 5.3). -/
theorem vadd_properNonemptySet_injective {p : ℕ} [Fact p.Prime] (S : ProperNonemptySet p)
    {x y : ZMod p} (h : x +ᵥ S = y +ᵥ S) : x = y := by
  let z : ZMod p := x - y
  have hz : z +ᵥ S = S := by
    calc
      z +ᵥ S = (-y + x) +ᵥ S := by simp [z, sub_eq_neg_add]
      _ = (-y) +ᵥ (x +ᵥ S) := add_vadd (-y) x S
      _ = (-y) +ᵥ (y +ᵥ S) := by rw [h]
      _ = (-y + y) +ᵥ S := (add_vadd (-y) y S).symm
      _ = S := by simp
  have hnsmul : ∀ n : ℕ, (n • z) +ᵥ S = S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul', add_vadd, ih, hz]
  by_contra hxy
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨a, ha⟩ := S.2.1
  have hex : ∃ b : ZMod p, b ∉ S.1 := by
    by_contra hnone
    push Not at hnone
    exact S.2.2 (Set.eq_univ_iff_forall.mpr hnone)
  obtain ⟨b, hb⟩ := hex
  let c : ZMod p := (b - a) * z⁻¹
  have hc_mul : c * z = b - a := by
    simp only [c, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hns : c.val • z = b - a := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hc_mul
  have hb_mem : b ∈ ((c.val • z) +ᵥ S).1 := by
    rw [coe_vadd_properNonemptySet, Finset.mem_vadd_finset]
    refine ⟨a, ha, ?_⟩
    simp [vadd_eq_add, hns]
  rw [hnsmul c.val] at hb_mem
  exact hb hb_mem

/-- Every orbit of `ProperNonemptySet p` under translation by $\mathbb{Z}/p\mathbb{Z}$ has
cardinality `p` when `p` is prime. -/
theorem ncard_orbit_properNonemptySet {p : ℕ} [Fact p.Prime] (S : ProperNonemptySet p) :
    (AddAction.orbit (ZMod p) S).ncard = p := by
  have hinj : Function.Injective (fun x : ZMod p ↦ x +ᵥ S) :=
    fun _ _ h ↦ vadd_properNonemptySet_injective S h
  have horb : AddAction.orbit (ZMod p) S = Set.range (fun x : ZMod p ↦ x +ᵥ S) := rfl
  rw [horb, Set.ncard_range_of_injective hinj, Nat.card_zmod]

/-- Canonical element `{0}` in `ProperNonemptySet p` for prime `p`. -/
def properNonemptySingletonZero (p : ℕ) [Fact p.Prime] : ProperNonemptySet p :=
  ⟨{0}, Finset.singleton_nonempty 0, by
    intro h
    have h1 : (1 : ZMod p) ∈ ({0} : Set (ZMod p)) := by
      simpa using (Set.eq_univ_iff_forall.mp h 1)
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)⟩

/-- Canonical orbit representative on `Quotient (AddAction.orbitRel (ZMod p) (ProperNonemptySet p))`
sending the orbit of `{0}` to `{0}`. -/
noncomputable def properNonemptyOrbitRep (p : ℕ) [Fact p.Prime]
    (q : Quotient (AddAction.orbitRel (ZMod p) (ProperNonemptySet p))) : ProperNonemptySet p := by
  classical
  exact if q = ⟦properNonemptySingletonZero p⟧ then properNonemptySingletonZero p else q.out

private lemma quotient_mk_properNonemptyOrbitRep (p : ℕ) [Fact p.Prime]
    (q : Quotient (AddAction.orbitRel (ZMod p) (ProperNonemptySet p))) :
    ⟦properNonemptyOrbitRep p q⟧ = q := by
  classical
  by_cases hq : q = ⟦properNonemptySingletonZero p⟧
  · simp [properNonemptyOrbitRep, hq]
  · simp [properNonemptyOrbitRep, hq, Quotient.out_eq]

private lemma properNonemptyOrbitRep_singletonZero (p : ℕ) [Fact p.Prime] :
    properNonemptyOrbitRep p ⟦properNonemptySingletonZero p⟧ = properNonemptySingletonZero p := by
  classical
  simp [properNonemptyOrbitRep]

/-- The equivariant partition class $\mathcal{S}_x$ of proper nonempty subsets of
$\mathbb{Z}/p\mathbb{Z}$ indexed by `x : ZMod p` with `{0} ∈ equivariantFinsetClass p 0`. -/
noncomputable def equivariantFinsetClass (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    Set (Finset (ZMod p)) :=
  {S : Finset (ZMod p) | ∃ hS : S.Nonempty ∧ (S : Set (ZMod p)) ≠ Set.univ,
    (⟨S, hS⟩ : ProperNonemptySet p) = x +ᵥ properNonemptyOrbitRep p ⟦⟨S, hS⟩⟧}

theorem mem_equivariantFinsetClass_nonempty_ne_univ {p : ℕ} [Fact p.Prime] {x : ZMod p}
    {S : Finset (ZMod p)} (hS : S ∈ equivariantFinsetClass p x) :
    S.Nonempty ∧ S ≠ Finset.univ := by
  rcases hS with ⟨⟨h1, h2⟩, _⟩
  exact ⟨h1, Finset.coe_eq_univ.not.mp h2⟩

private lemma properNonemptySet_mem_equivariantFinsetClass_iff {p : ℕ} [Fact p.Prime]
    {x : ZMod p} (S : ProperNonemptySet p) :
    S.1 ∈ equivariantFinsetClass p x ↔ S = x +ᵥ properNonemptyOrbitRep p ⟦S⟧ := by
  constructor
  · rintro ⟨hS, heq⟩; exact heq
  · intro heq; exact ⟨S.2, heq⟩

theorem vadd_mem_equivariantFinsetClass_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (x y : ZMod p) :
    (y +ᵥ S) ∈ equivariantFinsetClass p (x + y) ↔ S ∈ equivariantFinsetClass p x := by
  constructor
  · rintro ⟨hS', heq⟩
    have h1 : S.Nonempty := (Finset.vadd_finset_nonempty (a := y)).mp hS'.1
    have h2 : (S : Set (ZMod p)) ≠ Set.univ := fun h ↦ hS'.2 <| by
      simp [Finset.coe_vadd_finset, h]
    let S₀ : ProperNonemptySet p := ⟨S, h1, h2⟩
    let S₁ : ProperNonemptySet p := ⟨y +ᵥ S, hS'⟩
    have hyS : S₁ = y +ᵥ S₀ := rfl
    have hquot :
        (⟦y +ᵥ S₀⟧ : Quotient (AddAction.orbitRel (ZMod p) (ProperNonemptySet p))) = ⟦S₀⟧ :=
      Quotient.sound (AddAction.orbitRel_apply.mpr ⟨y, rfl⟩)
    rw [properNonemptySet_mem_equivariantFinsetClass_iff S₀]
    change S₁ = (x + y) +ᵥ properNonemptyOrbitRep p ⟦S₁⟧ at heq
    rw [hyS, hquot] at heq
    have hcancel := congrArg ((-y) +ᵥ ·) heq
    simpa [← add_vadd, add_comm x y] using hcancel
  · rintro ⟨hS, heq⟩
    let S₀ : ProperNonemptySet p := ⟨S, hS⟩
    have hyS_mem : (y +ᵥ S₀).1 ∈ equivariantFinsetClass p (x + y) := by
      rw [properNonemptySet_mem_equivariantFinsetClass_iff (y +ᵥ S₀)]
      have hquot : ⟦y +ᵥ S₀⟧ = ⟦S₀⟧ := Quotient.sound (AddAction.orbitRel_apply.mpr ⟨y, rfl⟩)
      rw [hquot]
      calc
        y +ᵥ S₀ = y +ᵥ (x +ᵥ properNonemptyOrbitRep p ⟦S₀⟧) := by rw [← heq]
        _ = (y + x) +ᵥ properNonemptyOrbitRep p ⟦S₀⟧ := (add_vadd y x _).symm
        _ = (x + y) +ᵥ properNonemptyOrbitRep p ⟦S₀⟧ := by rw [add_comm y x]
    exact hyS_mem

theorem singleton_mem_equivariantFinsetClass {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ({x} : Finset (ZMod p)) ∈ equivariantFinsetClass p x := by
  have h0 : ({0} : Finset (ZMod p)) ∈ equivariantFinsetClass p 0 := by
    rw [← show (properNonemptySingletonZero p).1 = {0} from rfl,
      properNonemptySet_mem_equivariantFinsetClass_iff, properNonemptyOrbitRep_singletonZero,
      zero_vadd]
  have hx := (vadd_mem_equivariantFinsetClass_iff (S := ({0} : Finset (ZMod p))) 0 x).mpr h0
  simpa using hx

theorem equivariantFinsetClass_disjoint {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hxy : x ≠ y) :
    Disjoint (equivariantFinsetClass p x) (equivariantFinsetClass p y) := by
  rw [Set.disjoint_left]
  intro S hx hy
  rcases hx with ⟨hS, hx'⟩
  rcases hy with ⟨_, hy'⟩
  exact hxy (vadd_properNonemptySet_injective (properNonemptyOrbitRep p ⟦⟨S, hS⟩⟧)
    (hx'.symm.trans hy'))

theorem iUnion_equivariantFinsetClass (p : ℕ) [Fact p.Prime] :
    (⋃ x : ZMod p, equivariantFinsetClass p x) =
      {S : Finset (ZMod p) | S.Nonempty ∧ S ≠ Finset.univ} := by
  ext S
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩; exact mem_equivariantFinsetClass_nonempty_ne_univ hx
  · rintro ⟨h1, h2⟩
    let S₀ : ProperNonemptySet p := ⟨S, h1, Finset.coe_eq_univ.not.mpr h2⟩
    have hrel : AddAction.orbitRel (ZMod p) (ProperNonemptySet p) S₀
        (properNonemptyOrbitRep p ⟦S₀⟧) :=
      Quotient.exact (quotient_mk_properNonemptyOrbitRep p ⟦S₀⟧).symm
    rcases hrel with ⟨x, hx⟩
    exact ⟨x, ⟨S₀.2, hx.symm⟩⟩

/-! ### Section 5.3: Bias patterns and $(C, F)$ sumsets for arbitrary prime $p$ -/

/-- Bias set $\mathrm{Bias}_n(S, k) \subseteq G_p^{(n)}$ (Equations (5.2)–(5.3)). -/
def biasSetP (p n : ℕ) (S : Finset (ZMod p)) (k : ℕ) : Set (Gp p) :=
  {g : Gp p | g ∈ gpLevel p n ∧
    (∀ x ∈ S, (2 ^ n : ℝ) / (p : ℝ) + (k : ℝ) ≤
      cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x})) ∧
    (∀ x ∉ S, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) ≤
      (2 ^ n : ℝ) / (p : ℝ) - (k : ℝ))}

lemma biasSetP_def (p n : ℕ) (S : Finset (ZMod p)) (k : ℕ) :
    biasSetP p n S k =
      {g : Gp p | g ∈ gpLevel p n ∧
        (∀ x ∈ S, (2 ^ n : ℝ) / (p : ℝ) + (k : ℝ) ≤
          cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x})) ∧
        (∀ x ∉ S, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) ≤
          (2 ^ n : ℝ) / (p : ℝ) - (k : ℝ))} := rfl

@[simp, grind =]
lemma mem_biasSetP_iff (p n : ℕ) (S : Finset (ZMod p)) (k : ℕ) (g : Gp p) :
    g ∈ biasSetP p n S k ↔
      g ∈ gpLevel p n ∧
        (∀ x ∈ S, (2 ^ n : ℝ) / (p : ℝ) + (k : ℝ) ≤
          cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x})) ∧
        (∀ x ∉ S, (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) ≤
          (2 ^ n : ℝ) / (p : ℝ) - (k : ℝ)) := Iff.rfl

/-- **Lemma 5.7 (i)**: $\mathrm{Bias}_n(S, k) + y\mathbf{1} = \mathrm{Bias}_n(S + y, k)$. -/
theorem lem_biasBase_shift (p n : ℕ) (S : Finset (ZMod p)) (k : ℕ) (y : ZMod p) :
    constFn p y +ᵥ biasSetP p n S k = biasSetP p n (y +ᵥ S) k := by
  have hsub : ∀ (T : Finset (ZMod p)) (z : ZMod p),
      constFn p z +ᵥ biasSetP p n T k ⊆ biasSetP p n (z +ᵥ T) k := by
    intro T z
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_biasSetP_iff] at hg ⊢
    dsimp only
    have hvadd : constFn p z +ᵥ g = g + constFn p z := by simp [vadd_eq_add, add_comm]
    rw [hvadd]
    refine ⟨(gpLevel p n).add_mem hg.1 (constFn_mem_gpLevel p n z), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [cylContent_add_constFn_preimage hg.1 x z]
      have hxz : x - z ∈ T := by
        rcases Finset.mem_vadd_finset.mp hx with ⟨t, ht, rfl⟩
        simpa [vadd_eq_add] using ht
      exact hg.2.1 (x - z) hxz
    · rw [cylContent_add_constFn_preimage hg.1 x z]
      have hxz : x - z ∉ T := fun h ↦
        hx (Finset.mem_vadd_finset.mpr ⟨x - z, h, by simp [vadd_eq_add]⟩)
      exact hg.2.2 (x - z) hxz
  refine Set.Subset.antisymm (hsub S y) ?_
  intro g hg
  have hback := hsub (y +ᵥ S) (-y) (Set.mem_vadd_set.mpr ⟨g, hg, rfl⟩)
  rw [neg_vadd_vadd] at hback
  exact Set.mem_vadd_set.mpr ⟨constFn p (-y) +ᵥ g, hback, by
    simp only [vadd_eq_add, ← add_assoc, ← constFn_add, add_neg_cancel, constFn_zero, zero_add]⟩

/-- **Lemma 5.7 (ii)**: if $k + k' > 0$ (in particular if $k, k' > 0$) and $S \neq S'$, then
$\mathrm{Bias}_n(S, k) \cap \mathrm{Bias}_n(S', k') = \varnothing$. -/
theorem lem_biasBase_disjoint {p n k k' : ℕ} (hpos : 0 < k + k')
    {S S' : Finset (ZMod p)} (hne : S ≠ S') :
    Disjoint (biasSetP p n S k) (biasSetP p n S' k') := by
  rw [Set.disjoint_left]
  intro g hg hg'
  rw [mem_biasSetP_iff] at hg hg'
  have hposR : (0 : ℝ) < (k : ℝ) + (k' : ℝ) := by exact_mod_cast hpos
  have hex : (∃ x ∈ S, x ∉ S') ∨ (∃ x ∈ S', x ∉ S) := by
    by_contra hnone
    push Not at hnone
    exact hne (Finset.Subset.antisymm (fun x hx ↦ hnone.1 x hx) (fun x hx ↦ hnone.2 x hx))
  rcases hex with ⟨x, hxS, hxS'⟩ | ⟨x, hxS', hxS⟩
  · have h1 := hg.2.1 x hxS
    have h2 := hg'.2.2 x hxS'
    linarith
  · have h1 := hg'.2.1 x hxS'
    have h2 := hg.2.2 x hxS
    linarith

lemma biasSetP_anti_radius {p n k k' : ℕ} (hkk' : k' ≤ k) (S : Finset (ZMod p)) :
    biasSetP p n S k ⊆ biasSetP p n S k' := by
  intro g hg
  rw [mem_biasSetP_iff] at hg ⊢
  have hR : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkk'
  exact ⟨hg.1, fun x hx ↦ by linarith [hg.2.1 x hx], fun x hx ↦ by linarith [hg.2.2 x hx]⟩

lemma hammingBall_add_biasSetP_subset {p n k k' : ℕ} (hkk' : k' ≤ k) (S : Finset (ZMod p)) :
    hammingBall p n k' + biasSetP p n S k ⊆ biasSetP p n S (k - k') := by
  rintro _ ⟨u, hu, g, hg, rfl⟩
  rw [mem_biasSetP_iff] at hg ⊢
  refine ⟨(gpLevel p n).add_mem hu.1 hg.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hge := cylContent_preimage_add_hammingBall_ge hg.1 hu x
    have hgeR : (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) ≤
        (cylContent n (((u + g : Gp p) : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) + (k' : ℝ) := by
      rw [add_comm u g]; exact_mod_cast hge
    have hsub : ((k - k' : ℕ) : ℝ) = (k : ℝ) - (k' : ℝ) := Nat.cast_sub hkk'
    linarith [hg.2.1 x hx]
  · have hle := cylContent_preimage_add_hammingBall_le hg.1 hu x
    have hleR : (cylContent n (((u + g : Gp p) : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) ≤
        (cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) : ℝ) + (k' : ℝ) := by
      rw [add_comm u g]; exact_mod_cast hle
    have hsub : ((k - k' : ℕ) : ℝ) = (k : ℝ) - (k' : ℝ) := Nat.cast_sub hkk'
    linarith [hg.2.2 x hx]

/-- **Definition 5.8**: for prime $p$ and $n, k \in \mathbb{N}$,
$C_p(0, n; k) = \bigcup_{S \in \mathcal{S}_0} \mathrm{Bias}_n(S, k)$. -/
noncomputable def baseCp (p : ℕ) [Fact p.Prime] (n k : ℕ) : Set (Gp p) :=
  ⋃ S ∈ equivariantFinsetClass p 0, biasSetP p n S k

lemma baseCp_def (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    baseCp p n k = ⋃ S ∈ equivariantFinsetClass p 0, biasSetP p n S k := rfl

@[simp, grind =]
lemma mem_baseCp_iff (p : ℕ) [Fact p.Prime] (n k : ℕ) (g : Gp p) :
    g ∈ baseCp p n k ↔ ∃ S ∈ equivariantFinsetClass p 0, g ∈ biasSetP p n S k := by
  simp only [baseCp_def, Set.mem_iUnion, exists_prop]

lemma baseCp_subset_gpLevel (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    baseCp p n k ⊆ (gpLevel p n : Set (Gp p)) := by
  intro g hg
  rcases (mem_baseCp_iff p n k g).mp hg with ⟨_, _, hgS⟩
  exact hgS.1

lemma baseCp_anti_radius (p : ℕ) [Fact p.Prime] {n k k' : ℕ} (hkk' : k' ≤ k) :
    baseCp p n k ⊆ baseCp p n k' := by
  intro g hg
  rcases (mem_baseCp_iff p n k g).mp hg with ⟨S, hS, hgS⟩
  exact (mem_baseCp_iff p n k' g).mpr ⟨S, hS, biasSetP_anti_radius hkk' S hgS⟩

lemma hammingBall_add_baseCp_subset (p : ℕ) [Fact p.Prime] {n k k' : ℕ} (hkk' : k' ≤ k) :
    hammingBall p n k' + baseCp p n k ⊆ baseCp p n (k - k') := by
  rintro _ ⟨u, hu, g, hg, rfl⟩
  rcases (mem_baseCp_iff p n k g).mp hg with ⟨S, hS, hgS⟩
  exact (mem_baseCp_iff p n (k - k') (u + g)).mpr
    ⟨S, hS, hammingBall_add_biasSetP_subset hkk' S (Set.mem_add.mpr ⟨u, hu, g, hgS, rfl⟩)⟩

/-- Exact characterization of $\mathbf{0} \in C_p(0, n; k)$: holds iff $p k \le 2^n$. -/
theorem zero_mem_baseCp_iff (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (0 : Gp p) ∈ baseCp p n k ↔ p * k ≤ 2 ^ n := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  rw [mem_baseCp_iff]
  constructor
  · rintro ⟨S, hS, _, _, hle⟩
    obtain ⟨_, hne_univ⟩ := mem_equivariantFinsetClass_nonempty_ne_univ hS
    have hex : ∃ x : ZMod p, x ∉ S := by
      by_contra hnone; push Not at hnone
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hnone)
    obtain ⟨x, hxS⟩ := hex
    have h0le : (0 : ℝ) ≤ (2 ^ n : ℝ) / (p : ℝ) - (k : ℝ) :=
      le_trans (Nat.cast_nonneg _) (hle x hxS)
    have hpkR : (p : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by
      have hk_le : (k : ℝ) ≤ (2 ^ n : ℝ) / (p : ℝ) := by linarith
      have := (le_div_iff₀ hp_pos).mp hk_le
      linarith
    exact_mod_cast hpkR
  · intro hpk
    refine ⟨{0}, singleton_mem_equivariantFinsetClass 0, (gpLevel p n).zero_mem, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      have hpre : ((0 : Gp p) : CantorSpace → ZMod p) ⁻¹' {0} = Set.univ := by ext ω; simp
      rw [hpre, cylContent_univ]
      have hpkR : (p : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hpk
      have hk_le : (k : ℝ) ≤ (2 ^ n : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
      have h2_le : (2 : ℝ) * ((2 ^ n : ℝ) / (p : ℝ)) ≤ (2 ^ n : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hp_pos]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
      push_cast
      linarith
    · intro x hx
      have hx0 : x ≠ 0 := by simpa [Finset.mem_singleton] using hx
      have hpre : ((0 : Gp p) : CantorSpace → ZMod p) ⁻¹' {x} = ∅ := by
        ext ω; simp [hx0.symm]
      rw [hpre, cylContent_empty, Nat.cast_zero]
      have hpkR : (p : ℝ) * (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hpk
      have hk_le : (k : ℝ) ≤ (2 ^ n : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
      linarith

/-- **Lemma 5.9**: if $x \in \mathbb{F}_p \setminus \{0\}$ and $k + k' > 0$, then
$(C_p(0, n; k) + x\mathbf{1}) \cap C_p(0, n; k') = \varnothing$. -/
theorem lem_cpDisjoint (p : ℕ) [Fact p.Prime] {n k k' : ℕ} {x : ZMod p} (hx : x ≠ 0)
    (hpos : 0 < k + k') :
    Disjoint (constFn p x +ᵥ baseCp p n k) (baseCp p n k') := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, rfl⟩ hg'
  rcases (mem_baseCp_iff p n k g).mp hg with ⟨S, hS, hgS⟩
  rcases (mem_baseCp_iff p n k' _).mp hg' with ⟨S', hS', hg'S'⟩
  have hshift : constFn p x +ᵥ g ∈ biasSetP p n (x +ᵥ S) k :=
    lem_biasBase_shift p n S k x ▸ Set.mem_vadd_set.mpr ⟨g, hgS, rfl⟩
  have hSx : x +ᵥ S ∈ equivariantFinsetClass p x := by
    simpa [zero_add] using (vadd_mem_equivariantFinsetClass_iff (S := S) 0 x).mpr hS
  have hne : x +ᵥ S ≠ S' := fun heq ↦
    Set.disjoint_left.mp (equivariantFinsetClass_disjoint hx) hSx (heq ▸ hS')
  exact Set.disjoint_left.mp (lem_biasBase_disjoint hpos hne) hshift hg'S'

/-- For $p = 2$, $C_2(0, n; k)$ agrees identically with `baseC2 n k` (Remark 5.1). -/
theorem baseCp_two_eq_baseC2 (n k : ℕ) : baseCp 2 n k = baseC2 n k := by
  ext g
  rw [mem_baseCp_iff, mem_baseC2_iff]
  constructor
  · rintro ⟨S, hS, hg_lvl, hge, _⟩
    have hS0 : S = {0} := by
      obtain ⟨hne, hnu⟩ := mem_equivariantFinsetClass_nonempty_ne_univ hS
      have hcard : S.card = 1 := by
        have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hne
        have hlt : S.card < 2 := by
          have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnu)
          simpa using h
        omega
      rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
      fin_cases a
      · rfl
      · exfalso
        have h1mem : ({1} : Finset (ZMod 2)) ∈ equivariantFinsetClass 2 1 :=
          singleton_mem_equivariantFinsetClass 1
        exact Set.disjoint_left.mp (equivariantFinsetClass_disjoint (by decide : (1 : ZMod 2) ≠ 0))
          h1mem hS
    subst hS0
    exact ⟨hg_lvl, by simpa using hge 0 (Finset.mem_singleton_self 0)⟩
  · rintro ⟨hg_lvl, hge⟩
    refine ⟨{0}, singleton_mem_equivariantFinsetClass 0, hg_lvl, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      simpa using hge
    · intro x hx
      have hx1 : x = 1 := by
        fin_cases x
        · exact absurd (Finset.mem_singleton_self 0) hx
        · rfl
      subst hx1
      have hcompl := cylContent_preimage_compl hg_lvl ({0} : Set (ZMod 2))
      have h01 : ({0} : Set (ZMod 2))ᶜ = {(1 : ZMod 2)} := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; revert z; decide
      rw [h01] at hcompl
      have hcomplR :
          (cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {1}) : ℝ) +
            (cylContent n ((g : CantorSpace → ZMod 2) ⁻¹' {0}) : ℝ) = (2 ^ n : ℝ) := by
        exact_mod_cast hcompl
      norm_num at hge ⊢
      linarith

/-- **Definition 5.11**: for prime $p$, $m \le n$, and $k \in \mathbb{N}$, $C_p(m, n; k)$ consists
of all $g \in G_p^{(n)}$ with $g_\tau \in C_p(0, n - m; k)$ for all $\tau \in \Omega_m$. -/
noncomputable def iterCp (p : ℕ) [Fact p.Prime] (m n k : ℕ) : Set (Gp p) :=
  {g : Gp p | g ∈ gpLevel p n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseCp p (n - m) k}

lemma iterCp_def (p : ℕ) [Fact p.Prime] (m n k : ℕ) :
    iterCp p m n k =
      {g : Gp p | g ∈ gpLevel p n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseCp p (n - m) k} :=
  rfl

@[simp, grind =]
lemma mem_iterCp_iff (p : ℕ) [Fact p.Prime] (m n k : ℕ) (g : Gp p) :
    g ∈ iterCp p m n k ↔
      g ∈ gpLevel p n ∧ ∀ τ : CantorPrefix m, restrictCyl τ g ∈ baseCp p (n - m) k := Iff.rfl

lemma iterCp_subset_gpLevel (p : ℕ) [Fact p.Prime] (m n k : ℕ) :
    iterCp p m n k ⊆ (gpLevel p n : Set (Gp p)) :=
  fun _ hg ↦ hg.1

lemma iterCp_zero (p : ℕ) [Fact p.Prime] (n k : ℕ) : iterCp p 0 n k = baseCp p n k := by
  ext g
  simp only [mem_iterCp_iff, Nat.sub_zero]
  constructor
  · intro h
    have h0 := h.2 Fin.elim0
    have hres : restrictCyl (Fin.elim0 : CantorPrefix 0) g = g := by ext ω; simp
    rwa [hres] at h0
  · intro h
    refine ⟨baseCp_subset_gpLevel p n k h, fun τ ↦ ?_⟩
    have hres : restrictCyl τ g = g := by ext ω; simp
    rwa [hres]

lemma zero_mem_iterCp_of_le (p : ℕ) [Fact p.Prime] {m n k : ℕ} (hk : p * k ≤ 2 ^ (n - m)) :
    (0 : Gp p) ∈ iterCp p m n k := by
  refine ⟨(gpLevel p n).zero_mem, fun τ ↦ ?_⟩
  rw [map_zero, zero_mem_baseCp_iff]
  exact hk

lemma iterCp_anti_radius (p : ℕ) [Fact p.Prime] {m n k k' : ℕ} (hkk' : k' ≤ k) :
    iterCp p m n k ⊆ iterCp p m n k' :=
  fun _ hg ↦ ⟨hg.1, fun τ ↦ baseCp_anti_radius p hkk' (hg.2 τ)⟩

lemma iterCp_add_hammingBall_subset (p : ℕ) [Fact p.Prime] {m n k k' : ℕ}
    (hmn : m ≤ n) (hkk' : k' ≤ k) :
    iterCp p m n k + hammingBall p n k' ⊆ iterCp p m n (k - k') := by
  rintro _ ⟨h, hh, u, hu, rfl⟩
  refine ⟨(gpLevel p n).add_mem hh.1 hu.1, fun τ ↦ ?_⟩
  rw [map_add, add_comm]
  exact hammingBall_add_baseCp_subset p hkk'
    (Set.mem_add.mpr ⟨restrictCyl τ u, restrictCyl_mem_hammingBall τ hu hmn,
      restrictCyl τ h, hh.2 τ, rfl⟩)

/-- **Lemma 5.12**: for prime $p$, $m \le n$, $k > 0$, $g, g' \in G_p^{(m)}$, and
$h, h' \in C_p(m, n; k)$, we have $g + h = g' + h'$ iff $g = g'$ and $h = h'$. -/
theorem lem_pShift (p : ℕ) [Fact p.Prime] {m n k : ℕ} (hk : 0 < k) {g g' h h' : Gp p}
    (hg : g ∈ gpLevel p m) (hg' : g' ∈ gpLevel p m)
    (hh : h ∈ iterCp p m n k) (hh' : h' ∈ iterCp p m n k) :
    g + h = g' + h' ↔ g = g' ∧ h = h' := by
  constructor
  · intro heq
    have hsub : g - g' = h' - h := sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm g' h'))
    have hg_sub : g - g' ∈ gpLevel p m := (gpLevel p m).sub_mem hg hg'
    have hzero : ∀ τ : CantorPrefix m, gpLevelFinEquiv p m ⟨g - g', hg_sub⟩ τ = 0 := by
      intro τ
      by_contra hne
      let x : ZMod p := gpLevelFinEquiv p m ⟨g - g', hg_sub⟩ τ
      have hres_eq : restrictCyl τ (g - g') = constFn p x :=
        restrictCyl_gpLevel_eq_constFn τ hg_sub
      have hres_h : restrictCyl τ h' = constFn p x +ᵥ restrictCyl τ h := by
        have hmap := congrArg (restrictCyl τ) hsub
        rw [hres_eq, map_sub] at hmap
        simp only [vadd_eq_add]
        exact eq_add_of_sub_eq hmap.symm
      have hmem1 : restrictCyl τ h' ∈ constFn p x +ᵥ baseCp p (n - m) k :=
        hres_h ▸ Set.mem_vadd_set.mpr ⟨restrictCyl τ h, hh.2 τ, rfl⟩
      exact Set.disjoint_left.mp (lem_cpDisjoint p hne (by omega)) hmem1 (hh'.2 τ)
    have hgg' : g - g' = 0 := by
      have hfun : gpLevelFinEquiv p m ⟨g - g', hg_sub⟩ = 0 := funext hzero
      exact congrArg Subtype.val ((gpLevelFinEquiv p m).injective (hfun.trans (map_zero _).symm))
    have h1 : g = g' := sub_eq_zero.mp hgg'
    subst h1
    exact ⟨rfl, add_left_cancel heq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Corollary 5.13**: for prime $p$, $m \le n$, $k > 0$, and $F \subseteq G_p^{(m)}$,
$|F + C_p(m, n; k)| = |F| \cdot |C_p(m, n; k)|$. -/
theorem cor_pSumset (p : ℕ) [Fact p.Prime] {m n k : ℕ} (hk : 0 < k) {F : Set (Gp p)}
    (hF : F ⊆ (gpLevel p m : Set (Gp p))) :
    (F + iterCp p m n k).ncard = F.ncard * (iterCp p m n k).ncard :=
  ncard_add_of_injOn fun _ hg _ hg' _ hh _ hh' heq ↦
    (lem_pShift p hk (hF hg) (hF hg') hh hh').mp heq

/-- Finite sumset $\sum_{i=1}^l C_p(n_{i-1}, n_i; k_i)$ in $G_p$ (with $n_0 = 0$). -/
noncomputable def sumIterCp (p : ℕ) [Fact p.Prime] (n k : ℕ → ℕ) : ℕ → Set (Gp p)
  | 0 => {0}
  | l + 1 => sumIterCp p n k l + iterCp p (n l) (n (l + 1)) (k (l + 1))

@[simp]
lemma sumIterCp_zero (p : ℕ) [Fact p.Prime] (n k : ℕ → ℕ) : sumIterCp p n k 0 = {0} := rfl

lemma sumIterCp_succ (p : ℕ) [Fact p.Prime] (n k : ℕ → ℕ) (l : ℕ) :
    sumIterCp p n k (l + 1) = sumIterCp p n k l + iterCp p (n l) (n (l + 1)) (k (l + 1)) := rfl

lemma sumIterCp_one (p : ℕ) [Fact p.Prime] {n k : ℕ → ℕ} (hn0 : n 0 = 0) :
    sumIterCp p n k 1 = baseCp p (n 1) (k 1) := by
  rw [sumIterCp_succ, sumIterCp_zero, hn0, iterCp_zero]
  ext g; simp

lemma sumIterCp_subset_gpLevel (p : ℕ) [Fact p.Prime] {n k : ℕ → ℕ} (hmono : Monotone n) :
    ∀ l : ℕ, sumIterCp p n k l ⊆ (gpLevel p (n l) : Set (Gp p))
  | 0 => by
    intro g hg
    rw [sumIterCp_zero, Set.mem_singleton_iff] at hg
    exact hg ▸ (gpLevel p (n 0)).zero_mem
  | l + 1 => by
    rintro _ ⟨a, ha, c, hc, rfl⟩
    exact (gpLevel p (n (l + 1))).add_mem
      (gpLevel_mono (hmono (Nat.le_succ l)) (sumIterCp_subset_gpLevel p hmono l ha)) hc.1

lemma sumIterCp_anti_radius (p : ℕ) [Fact p.Prime] {n k k' : ℕ → ℕ}
    (hkk' : ∀ i, 1 ≤ i → k' i ≤ k i) :
    ∀ l : ℕ, sumIterCp p n k l ⊆ sumIterCp p n k' l
  | 0 => Set.Subset.rfl
  | l + 1 =>
    Set.add_subset_add (sumIterCp_anti_radius p hkk' l)
      (iterCp_anti_radius p (hkk' (l + 1) (Nat.succ_pos l)))

lemma sumIterCp_subset_succ (p : ℕ) [Fact p.Prime] {n k : ℕ → ℕ} {l : ℕ}
    (hk : p * k (l + 1) ≤ 2 ^ (n (l + 1) - n l)) :
    sumIterCp p n k l ⊆ sumIterCp p n k (l + 1) := by
  intro a ha
  exact Set.mem_add.mpr ⟨a, ha, 0, zero_mem_iterCp_of_le p hk, add_zero a⟩

lemma sumIterCp_mono_level (p : ℕ) [Fact p.Prime] {n k : ℕ → ℕ}
    (hk : ∀ l, p * k (l + 1) ≤ 2 ^ (n (l + 1) - n l)) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    sumIterCp p n k l₁ ⊆ sumIterCp p n k l₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans (sumIterCp_subset_succ p (hk m))

/-- **Lemma 5.15**: for prime $p$, $0 = n_0 < n_1 < \dots < n_l$, $k_i, k'_i > 0$ ($1 \le i \le l$,
$l \ge 1$), and $x \in \mathbb{F}_p \setminus \{0\}$, setting
$A = \sum_{i=1}^l C_p(n_{i-1}, n_i; k_i)$ and $A' = \sum_{i=1}^l C_p(n_{i-1}, n_i; k'_i)$, we have
$(A + x\mathbf{1}) \cap A' = \varnothing$. -/
theorem lem_pCshift (p : ℕ) [Fact p.Prime] {n k k' : ℕ → ℕ} (hn0 : n 0 = 0) (hmono : Monotone n)
    {x : ZMod p} (hx : x ≠ 0) :
    ∀ {l : ℕ}, 1 ≤ l →
      (∀ i, 1 ≤ i → i ≤ l → 0 < k i ∧ 0 < k' i) →
      Disjoint (constFn p x +ᵥ sumIterCp p n k l) (sumIterCp p n k' l)
  | 0, hl, _ => by omega
  | 1, _, hk => by
    rw [sumIterCp_one p hn0, sumIterCp_one p hn0]
    have h1 := hk 1 le_rfl le_rfl
    exact lem_cpDisjoint p hx (by omega)
  | l + 2, _, hk => by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨g, hg, c, hc, rfl⟩, rfl⟩ ⟨g', hg', c', hc', heq⟩
    let kmin : ℕ := min (k (l + 2)) (k' (l + 2))
    have hkmin_pos : 0 < kmin :=
      lt_min (hk (l + 2) (by omega) le_rfl).1 (hk (l + 2) (by omega) le_rfl).2
    have hg_lvl : constFn p x + g ∈ gpLevel p (n (l + 1)) :=
      (gpLevel p (n (l + 1))).add_mem (constFn_mem_gpLevel p _ x)
        (sumIterCp_subset_gpLevel p hmono (l + 1) hg)
    have hg'_lvl : g' ∈ gpLevel p (n (l + 1)) := sumIterCp_subset_gpLevel p hmono (l + 1) hg'
    have hc_min : c ∈ iterCp p (n (l + 1)) (n (l + 2)) kmin :=
      iterCp_anti_radius p (min_le_left _ _) hc
    have hc'_min : c' ∈ iterCp p (n (l + 1)) (n (l + 2)) kmin :=
      iterCp_anti_radius p (min_le_right _ _) hc'
    have heq' : (constFn p x + g) + c = g' + c' := by
      have h1 : g' + c' = constFn p x +ᵥ (g + c) := heq
      rw [vadd_eq_add] at h1
      rw [h1, add_assoc]
    obtain ⟨hgg', _⟩ := (lem_pShift p hkmin_pos hg_lvl hg'_lvl hc_min hc'_min).mp heq'
    have hih := lem_pCshift p hn0 hmono hx (l := l + 1) (by omega)
      (fun i hi1 hil ↦ hk i hi1 (by omega))
    exact Set.disjoint_left.mp hih ⟨g, hg, hgg'⟩ hg'

/-- Adding a Hamming ball $U(n_j, k'_j)$ ($1 \le j \le l$) shifts the $j$-th summand of
`sumIterCp` by $k'_j$. -/
theorem sumIterCp_add_hammingBall_subset (p : ℕ) [Fact p.Prime] {n k k' : ℕ → ℕ}
    (hmono : Monotone n) (hkk' : ∀ i, 1 ≤ i → k' i ≤ k i) {l j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    sumIterCp p n k l + hammingBall p (n j) (k' j) ⊆
      sumIterCp p n (fun i ↦ k i - k' i) l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_lt_of_le hjl with rfl | hlt
    · rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, u, hu, rfl⟩
      have ha' : a ∈ sumIterCp p n (fun i ↦ k i - k' i) l :=
        sumIterCp_anti_radius p (fun i _ ↦ Nat.sub_le (k i) (k' i)) l ha
      have hcu : c + u ∈ iterCp p (n l) (n (l + 1)) (k (l + 1) - k' (l + 1)) :=
        iterCp_add_hammingBall_subset p (hmono (Nat.le_succ l))
          (hkk' (l + 1) (Nat.succ_pos l)) (Set.mem_add.mpr ⟨c, hc, u, hu, rfl⟩)
      exact Set.mem_add.mpr ⟨a, ha', c + u, hcu, by dsimp only; abel⟩
    · rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, u, hu, rfl⟩
      have hau : a + u ∈ sumIterCp p n (fun i ↦ k i - k' i) l :=
        ih (Nat.lt_succ_iff.mp hlt) (Set.mem_add.mpr ⟨a, ha, u, hu, rfl⟩)
      have hc' : c ∈ iterCp p (n l) (n (l + 1)) (k (l + 1) - k' (l + 1)) :=
        iterCp_anti_radius p (Nat.sub_le _ _) hc
      exact Set.mem_add.mpr ⟨a + u, hau, c, hc', by dsimp only; abel⟩

end Papers.arxiv_1608_01014
