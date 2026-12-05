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

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.DFinsupp.Encodable

/-!
# Group Model, Cylinder Content, Restrictions, and Hamming Balls for $G_p$

Formalization of the two presentations of $\mathbb{F}_p^\omega$, dyadic cylinder sets, cylinder
content, cylinder restrictions $g_\tau$, and Hamming balls $U(n, k)$ and $V(n, k)$ for the
countable direct sum $G_p = \bigoplus_{n=1}^{\infty} \mathbb{F}_p$ (Sections 3 and 5.1 of
`Bohr_and_recurrence_revision2_Nov17.tex`).

## Main declarations

- **Cantor space and cylinders**:
  `Papers.arxiv_1608_01014.CantorSpace`, `Papers.arxiv_1608_01014.CantorPrefix`,
  `Papers.arxiv_1608_01014.projPrefix`, `Papers.arxiv_1608_01014.cylinder`,
  `Papers.arxiv_1608_01014.concatPrefix`, `Papers.arxiv_1608_01014.concatFin`,
  `Papers.arxiv_1608_01014.concatPrefixEquiv`.
- **Two presentations of $\mathbb{F}_p^\omega$ and finite-level subgroups**:
  `Papers.arxiv_1608_01014.GpDirectSum`, `Papers.arxiv_1608_01014.GpLevelPred`,
  `Papers.arxiv_1608_01014.Gp`, `Papers.arxiv_1608_01014.gpLevel`,
  `Papers.arxiv_1608_01014.constFn`, `Papers.arxiv_1608_01014.constOne`,
  `Papers.arxiv_1608_01014.gpLevelFinEquiv`, `Papers.arxiv_1608_01014.gpLevel_mono`,
  `Papers.arxiv_1608_01014.iSup_gpLevel_eq_top`,
  `Papers.arxiv_1608_01014.gpLevel_zero_eq_const`, `Papers.arxiv_1608_01014.natCard_gpLevel`.
- **Explicit countable basis and isomorphism $G_p^{\oplus} \simeq G_p$**:
  `Papers.arxiv_1608_01014.cantorBasisIndexEquiv`, `Papers.arxiv_1608_01014.cylIndicator`,
  `Papers.arxiv_1608_01014.gpBasisVec`, `Papers.arxiv_1608_01014.gpBasisCoord`,
  `Papers.arxiv_1608_01014.gpBasis`, `Papers.arxiv_1608_01014.gpDirectSumEquivGp`,
  `Papers.arxiv_1608_01014.gpDirectSumAddEquivGp`, `Papers.arxiv_1608_01014.instCountableGp`,
  `Papers.arxiv_1608_01014.instInfiniteGp`.
- **Cylinder content and restrictions**:
  `Papers.arxiv_1608_01014.cylContent`, `Papers.arxiv_1608_01014.cylContent_le_two_pow`,
  `Papers.arxiv_1608_01014.cylContent_preimage_eq`,
  `Papers.arxiv_1608_01014.cylContent_preimage_union`, `Papers.arxiv_1608_01014.restrictCyl`,
  `Papers.arxiv_1608_01014.restrictCyl_mem_gpLevel`,
  `Papers.arxiv_1608_01014.restrictCyl_gpLevel_eq_constFn`,
  `Papers.arxiv_1608_01014.gpLevelSplitEquiv`.
- **Hamming balls $U(n, k)$ and $V(n, k)$ (Section 3.3, Lemma 3.2)**:
  `Papers.arxiv_1608_01014.hammingBall`, `Papers.arxiv_1608_01014.shiftedHammingBall`,
  `Papers.arxiv_1608_01014.closure_hammingBall_one_eq`,
  `Papers.arxiv_1608_01014.smul_mem_hammingBall_one`,
  `Papers.arxiv_1608_01014.sum_mem_hammingBall`,
  `Papers.arxiv_1608_01014.restrictCyl_mem_hammingBall`,
  `Papers.arxiv_1608_01014.restrictCyl_mem_shiftedHammingBall`,
  `Papers.arxiv_1608_01014.card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall`.

## Source correspondence

- Section 3.1 and Section 5.1: `GpDirectSum`, `CantorSpace`, `CantorPrefix`, `projPrefix`, `Gp`,
  `gpLevel`, `gpLevelFinEquiv`, `constFn`, `constOne`, `gpDirectSumEquivGp`.
- Section 3.2: `cylinder`, `cylContent`, `cylContent_le_two_pow`, `cylContent_preimage_eq`,
  `cylContent_preimage_union`, `concatPrefix`, `concatFin`, `concatPrefixEquiv`, `restrictCyl`,
  `gpLevelSplitEquiv`.
- Section 3.3 and Lemma 3.2: `hammingBall`, `shiftedHammingBall`, `closure_hammingBall_one_eq`,
  `smul_mem_hammingBall_one`, `sum_mem_hammingBall`, `restrictCyl_mem_hammingBall`,
  `restrictCyl_mem_shiftedHammingBall`, `card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall`.
-/

@[expose] public section

namespace Papers.arxiv_1608_01014

open DirectSum

/-! ### Cantor space, finite prefixes, cylinders, and concatenation -/

/-- The Cantor space $\Omega = \{0, 1\}^{\mathbb{N}}$. -/
abbrev CantorSpace : Type := ℕ → Fin 2

/-- The space $\Omega_n = \{0, 1\}^{\{0, \dots, n-1\}}$ of binary words of length `n`. -/
abbrev CantorPrefix (n : ℕ) : Type := Fin n → Fin 2

/-- Projection $\pi_n : \Omega \to \Omega_n$ onto the first `n` coordinates. -/
def projPrefix (n : ℕ) (ω : CantorSpace) : CantorPrefix n := fun i ↦ ω i.1

lemma projPrefix_def (n : ℕ) (ω : CantorSpace) :
    projPrefix n ω = fun i : Fin n ↦ ω i.1 := rfl

@[simp, grind =]
lemma projPrefix_apply (n : ℕ) (ω : CantorSpace) (i : Fin n) : projPrefix n ω i = ω i.1 := rfl

/-- Cylinder set $[\tau] = \pi_n^{-1}(\{\tau\})$ determined by a length-`n` binary prefix `τ`. -/
def cylinder {n : ℕ} (τ : CantorPrefix n) : Set CantorSpace := projPrefix n ⁻¹' {τ}

lemma cylinder_def {n : ℕ} (τ : CantorPrefix n) : cylinder τ = projPrefix n ⁻¹' {τ} := rfl

@[simp, grind =]
lemma mem_cylinder_iff {n : ℕ} (τ : CantorPrefix n) (ω : CantorSpace) :
    ω ∈ cylinder τ ↔ projPrefix n ω = τ := Iff.rfl

lemma mem_cylinder_iff_forall {n : ℕ} (τ : CantorPrefix n) (ω : CantorSpace) :
    ω ∈ cylinder τ ↔ ∀ i : Fin n, ω i.1 = τ i := by simp [funext_iff]

lemma cylinder_zero (τ : CantorPrefix 0) : cylinder τ = Set.univ := by
  ext ω; simp [Subsingleton.elim (projPrefix 0 ω) τ]

lemma cylinder_disjoint_of_ne {n : ℕ} {τ₁ τ₂ : CantorPrefix n} (h : τ₁ ≠ τ₂) :
    Disjoint (cylinder τ₁) (cylinder τ₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂; rw [mem_cylinder_iff] at h₁ h₂; exact h (h₁.symm.trans h₂)

lemma iUnion_cylinder (n : ℕ) : (⋃ τ : CantorPrefix n, cylinder τ) = Set.univ := by
  ext ω; simp

/-- Concatenation $\tau \omega$ of a length-`m` prefix `τ` with an infinite sequence `ω`. -/
def concatPrefix {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) : CantorSpace :=
  fun i ↦ if hi : i < m then τ ⟨i, hi⟩ else ω (i - m)

lemma concatPrefix_def {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) :
    concatPrefix τ ω = fun i ↦ if hi : i < m then τ ⟨i, hi⟩ else ω (i - m) := rfl

lemma concatPrefix_lt {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) {i : ℕ} (hi : i < m) :
    concatPrefix τ ω i = τ ⟨i, hi⟩ := dite_eq_left hi

lemma concatPrefix_ge {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) {i : ℕ} (hi : m ≤ i) :
    concatPrefix τ ω i = ω (i - m) := dite_eq_right (Nat.not_lt_of_ge hi)

@[simp, grind =]
lemma concatPrefix_add {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) (j : ℕ) :
    concatPrefix τ ω (m + j) = ω j := by
  rw [concatPrefix_ge τ ω (Nat.le_add_right m j), Nat.add_sub_cancel_left]

@[simp, grind =]
lemma projPrefix_concatPrefix {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) :
    projPrefix m (concatPrefix τ ω) = τ := by
  funext i; exact concatPrefix_lt τ ω i.isLt

lemma concatPrefix_mem_cylinder_self {m : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) :
    concatPrefix τ ω ∈ cylinder τ := by simp

lemma cylinder_nonempty {n : ℕ} (τ : CantorPrefix n) : (cylinder τ).Nonempty :=
  ⟨concatPrefix τ (fun _ ↦ 0), concatPrefix_mem_cylinder_self τ _⟩

lemma concatPrefix_projPrefix_drop (m : ℕ) (ω : CantorSpace) :
    concatPrefix (projPrefix m ω) (fun j ↦ ω (m + j)) = ω := by
  funext i
  by_cases hi : i < m
  · simp [concatPrefix_lt _ _ hi]
  · have hmi : m ≤ i := Nat.le_of_not_lt hi
    rw [concatPrefix_ge _ _ hmi, Nat.add_sub_cancel' hmi]

@[simp]
lemma concatPrefix_zero (τ : CantorPrefix 0) (ω : CantorSpace) : concatPrefix τ ω = ω := by
  funext i; exact concatPrefix_ge τ ω (Nat.zero_le i)

/-- Concatenation $\tau \sigma$ of a length-`m` prefix and a length-`k` prefix. -/
def concatFin {m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k) : CantorPrefix (m + k) :=
  Fin.append τ σ

lemma concatFin_def {m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k) :
    concatFin τ σ = Fin.append τ σ := rfl

@[simp, grind =]
lemma concatFin_castAdd {m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k) (i : Fin m) :
    concatFin τ σ (Fin.castAdd k i) = τ i := Fin.append_left τ σ i

@[simp, grind =]
lemma concatFin_natAdd {m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k) (j : Fin k) :
    concatFin τ σ (Fin.natAdd m j) = σ j := Fin.append_right τ σ j

/-- Append a single bit `b` at the end of a length-`n` prefix `τ`. -/
def snocBit {n : ℕ} (τ : CantorPrefix n) (b : Fin 2) : CantorPrefix (n + 1) :=
  Fin.snoc (α := fun _ ↦ Fin 2) τ b

@[simp, grind =]
lemma snocBit_castSucc {n : ℕ} (τ : CantorPrefix n) (b : Fin 2) (i : Fin n) :
    snocBit τ b i.castSucc = τ i :=
  @Fin.snoc_castSucc n (fun _ ↦ Fin 2) b τ i

@[simp, grind =]
lemma snocBit_last {n : ℕ} (τ : CantorPrefix n) (b : Fin 2) :
    snocBit τ b (Fin.last n) = b :=
  @Fin.snoc_last n (fun _ ↦ Fin 2) b τ

lemma snocBit_ne_of_ne_bit {n : ℕ} (τ₁ τ₂ : CantorPrefix n) {a b : Fin 2} (hab : a ≠ b) :
    snocBit τ₁ a ≠ snocBit τ₂ b := by
  intro h; apply hab; simpa using congrFun h (Fin.last n)

/-- Equivalence between pairs of prefixes `(τ, σ)` and concatenated prefixes of length `m + k`. -/
def concatPrefixEquiv (m k : ℕ) : CantorPrefix m × CantorPrefix k ≃ CantorPrefix (m + k) :=
  Fin.appendEquiv m k

@[simp, grind =]
lemma concatPrefixEquiv_apply {m k : ℕ} (p : CantorPrefix m × CantorPrefix k) :
    concatPrefixEquiv m k p = concatFin p.1 p.2 := rfl

@[simp, grind =]
lemma concatPrefixEquiv_symm_apply {m k : ℕ} (ρ : CantorPrefix (m + k)) :
    (concatPrefixEquiv m k).symm ρ =
      (fun i : Fin m ↦ ρ (Fin.castAdd k i), fun j : Fin k ↦ ρ (Fin.natAdd m j)) := rfl

lemma concatPrefix_concatFin {m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k)
    (ω : CantorSpace) :
    concatPrefix τ (concatPrefix σ ω) = concatPrefix (concatFin τ σ) ω := by
  funext i
  by_cases him : i < m
  · have himk : i < m + k := Nat.lt_of_lt_of_le him (Nat.le_add_right m k)
    rw [concatPrefix_lt _ _ him, concatPrefix_lt _ _ himk]
    exact (concatFin_castAdd τ σ ⟨i, him⟩).symm
  · have hmi : m ≤ i := Nat.le_of_not_lt him
    rw [concatPrefix_ge _ _ hmi]
    by_cases himk : i < m + k
    · have hik : i - m < k := Nat.sub_lt_left_of_lt_add hmi himk
      rw [concatPrefix_lt _ _ hik, concatPrefix_lt _ _ himk]
      have hEq : (⟨i, himk⟩ : Fin (m + k)) = Fin.natAdd m ⟨i - m, hik⟩ :=
        Fin.ext (Nat.add_sub_cancel' hmi).symm
      rw [hEq, concatFin_natAdd]
    · have hmk : m + k ≤ i := Nat.le_of_not_lt himk
      rw [concatPrefix_ge _ _ (Nat.le_sub_of_add_le' hmk), concatPrefix_ge _ _ hmk, Nat.sub_sub]

lemma projPrefix_add_concatPrefix {m k : ℕ} (τ : CantorPrefix m) (ω : CantorSpace) :
    projPrefix (m + k) (concatPrefix τ ω) = concatFin τ (projPrefix k ω) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [projPrefix_apply, concatPrefix_lt _ _ a.isLt]
  · simp [projPrefix_apply]

/-! ### Two presentations of $G_p$ and finite-level subgroups $G_p^{(n)}$ -/

/-- The countable direct sum presentation $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/p\mathbb{Z}$
of $G_p$. -/
abbrev GpDirectSum (p : ℕ) : Type := ⨁ _ : ℕ, ZMod p

/-- Predicate expressing that `g : CantorSpace → ZMod p` belongs to level `n`, i.e. factors
through $\pi_n$. -/
def GpLevelPred (p n : ℕ) (g : CantorSpace → ZMod p) : Prop :=
  ∃ f : CantorPrefix n → ZMod p, g = f ∘ projPrefix n

lemma gpLevelPred_def (p n : ℕ) (g : CantorSpace → ZMod p) :
    GpLevelPred p n g ↔ ∃ f : CantorPrefix n → ZMod p, g = f ∘ projPrefix n := Iff.rfl

lemma gpLevelPred_iff_const {p n : ℕ} {g : CantorSpace → ZMod p} :
    GpLevelPred p n g ↔
      ∀ ω₁ ω₂ : CantorSpace, projPrefix n ω₁ = projPrefix n ω₂ → g ω₁ = g ω₂ := by
  constructor
  · rintro ⟨f, rfl⟩ ω₁ ω₂ h; simp [h]
  · intro h
    refine ⟨fun τ ↦ g (concatPrefix τ (fun _ ↦ 0)), ?_⟩
    funext ω
    exact h ω (concatPrefix (projPrefix n ω) (fun _ ↦ 0)) (projPrefix_concatPrefix _ _).symm

lemma gpLevelPred_mono {p m n : ℕ} (hmn : m ≤ n) {g : CantorSpace → ZMod p}
    (hg : GpLevelPred p m g) : GpLevelPred p n g := by
  rw [gpLevelPred_iff_const] at hg ⊢
  intro ω₁ ω₂ h
  apply hg
  funext i
  simpa [projPrefix_apply] using congrFun h (Fin.castLE hmn i)

/-- The locally constant function presentation of $G_p$ as a $\mathbb{Z}/p\mathbb{Z}$-submodule
of $\Omega \to \mathbb{Z}/p\mathbb{Z}$. -/
def Gp (p : ℕ) : Submodule (ZMod p) (CantorSpace → ZMod p) where
  carrier := {g : CantorSpace → ZMod p | ∃ n : ℕ, GpLevelPred p n g}
  zero_mem' := ⟨0, ⟨0, rfl⟩⟩
  add_mem' := by
    rintro g₁ g₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    obtain ⟨f₁, rfl⟩ := gpLevelPred_mono (le_max_left n₁ n₂) hn₁
    obtain ⟨f₂, rfl⟩ := gpLevelPred_mono (le_max_right n₁ n₂) hn₂
    exact ⟨f₁ + f₂, rfl⟩
  smul_mem' := by rintro c g ⟨n, f, rfl⟩; exact ⟨n, c • f, rfl⟩

@[simp, grind =]
lemma mem_gp_iff (p : ℕ) (g : CantorSpace → ZMod p) :
    g ∈ Gp p ↔ ∃ n : ℕ, GpLevelPred p n g := Iff.rfl

@[ext]
lemma gp_ext {p : ℕ} {g₁ g₂ : Gp p}
    (h : ∀ ω : CantorSpace, (g₁ : CantorSpace → ZMod p) ω = (g₂ : CantorSpace → ZMod p) ω) :
    g₁ = g₂ := Subtype.ext (funext h)

/-- The finite-level subgroup/submodule $G_p^{(n)} \subseteq G_p$ of functions factoring through
$\pi_n$. -/
def gpLevel (p n : ℕ) : Submodule (ZMod p) (Gp p) where
  carrier := {g : Gp p | GpLevelPred p n (g : CantorSpace → ZMod p)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro g₁ g₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩; exact ⟨f₁ + f₂, by funext ω; simp [hf₁, hf₂]⟩
  smul_mem' := by rintro c g ⟨f, hf⟩; exact ⟨c • f, by funext ω; simp [hf]⟩

@[simp, grind =]
lemma mem_gpLevel_iff (p n : ℕ) (g : Gp p) :
    g ∈ gpLevel p n ↔ GpLevelPred p n (g : CantorSpace → ZMod p) := Iff.rfl

lemma mem_gpLevel_iff_const (p n : ℕ) (g : Gp p) :
    g ∈ gpLevel p n ↔
      ∀ ω₁ ω₂ : CantorSpace, projPrefix n ω₁ = projPrefix n ω₂ →
        (g : CantorSpace → ZMod p) ω₁ = (g : CantorSpace → ZMod p) ω₂ := gpLevelPred_iff_const

lemma exists_mem_gpLevel {p : ℕ} (g : Gp p) : ∃ n : ℕ, g ∈ gpLevel p n := g.2

/-- Monotonicity of finite levels: $G_p^{(m)} \le G_p^{(n)}$ for `m ≤ n`. -/
theorem gpLevel_mono {p m n : ℕ} (hmn : m ≤ n) : gpLevel p m ≤ gpLevel p n :=
  fun _ hg ↦ gpLevelPred_mono hmn hg

/-- The union of all finite levels $G_p^{(n)}$ equals $G_p$ as submodules. -/
theorem iSup_gpLevel_submodule_eq_top (p : ℕ) : ⨆ n : ℕ, gpLevel p n = ⊤ := by
  rw [eq_top_iff]; intro g _; obtain ⟨n, hn⟩ := g.2; exact Submodule.mem_iSup_of_mem n hn

/-- The union of all finite levels $G_p^{(n)}$ equals $G_p$ as additive subgroups. -/
theorem iSup_gpLevel_eq_top (p : ℕ) : ⨆ n : ℕ, (gpLevel p n).toAddSubgroup = ⊤ := by
  rw [eq_top_iff]; intro g _; obtain ⟨n, hn⟩ := g.2; exact AddSubgroup.mem_iSup_of_mem n hn

/-- The constant function $x \mathbf{1} \in G_p$ taking value `x` everywhere. -/
def constFn (p : ℕ) (x : ZMod p) : Gp p := ⟨fun _ ↦ x, ⟨0, ⟨fun _ ↦ x, rfl⟩⟩⟩

lemma constFn_def (p : ℕ) (x : ZMod p) :
    (constFn p x : CantorSpace → ZMod p) = fun _ ↦ x := rfl

@[simp, grind =]
lemma constFn_apply (p : ℕ) (x : ZMod p) (ω : CantorSpace) :
    (constFn p x : CantorSpace → ZMod p) ω = x := rfl

/-- The constant-one function $\mathbf{1} \in G_p$. -/
def constOne (p : ℕ) : Gp p := constFn p 1

lemma constOne_def (p : ℕ) : constOne p = constFn p 1 := rfl

@[simp, grind =]
lemma constOne_apply (p : ℕ) (ω : CantorSpace) : (constOne p : CantorSpace → ZMod p) ω = 1 := rfl

lemma constFn_eq_smul_constOne (p : ℕ) (x : ZMod p) : constFn p x = x • constOne p := by
  ext ω; simp

@[simp]
lemma constFn_zero (p : ℕ) : constFn p 0 = 0 := by ext ω; simp

@[simp]
lemma constFn_add (p : ℕ) (x y : ZMod p) : constFn p (x + y) = constFn p x + constFn p y := by
  ext ω; simp

@[simp]
lemma constFn_smul (p : ℕ) (c x : ZMod p) : constFn p (c * x) = c • constFn p x := by
  ext ω; simp

lemma constFn_mem_gpLevel (p n : ℕ) (x : ZMod p) : constFn p x ∈ gpLevel p n :=
  ⟨fun _ ↦ x, rfl⟩

lemma constOne_mem_gpLevel (p n : ℕ) : constOne p ∈ gpLevel p n :=
  constFn_mem_gpLevel p n 1

/-- Membership in $G_p^{(0)}$ characterizes constant functions. -/
lemma mem_gpLevel_zero_iff (p : ℕ) (g : Gp p) :
    g ∈ gpLevel p 0 ↔ ∃ x : ZMod p, g = constFn p x := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f Fin.elim0, ?_⟩
    ext ω
    simpa [Subsingleton.elim (projPrefix 0 ω) Fin.elim0] using congrFun hf ω
  · rintro ⟨x, rfl⟩; exact constFn_mem_gpLevel p 0 x

/-- The level-0 subgroup $G_p^{(0)}$ coincides with the range of constant functions $x\mathbf{1}$.
-/
theorem gpLevel_zero_eq_const (p : ℕ) : (gpLevel p 0 : Set (Gp p)) = Set.range (constFn p) := by
  ext g
  rw [SetLike.mem_coe, mem_gpLevel_zero_iff, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Explicit $\mathbb{Z}/p\mathbb{Z}$-linear isomorphism between $G_p^{(n)}$ and
$(\mathbb{Z}/p\mathbb{Z})^{\Omega_n}$. -/
def gpLevelFinEquiv (p n : ℕ) : gpLevel p n ≃ₗ[ZMod p] (CantorPrefix n → ZMod p) where
  toFun g τ := (g.1 : CantorSpace → ZMod p) (concatPrefix τ (fun _ ↦ 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨⟨f ∘ projPrefix n, ⟨n, f, rfl⟩⟩, ⟨f, rfl⟩⟩
  left_inv g := by
    obtain ⟨⟨g0, hg0⟩, ⟨f, hf⟩⟩ := g
    apply Subtype.ext; apply Subtype.ext; funext ω
    change g0 (concatPrefix (projPrefix n ω) (fun _ ↦ 0)) = g0 ω
    exact (gpLevelPred_iff_const.mp ⟨f, hf⟩) _ _ (projPrefix_concatPrefix _ _)
  right_inv f := by
    funext τ
    change f (projPrefix n (concatPrefix τ (fun _ ↦ 0))) = f τ
    rw [projPrefix_concatPrefix]

@[simp, grind =]
lemma gpLevelFinEquiv_apply (p n : ℕ) (g : gpLevel p n) (τ : CantorPrefix n) :
    gpLevelFinEquiv p n g τ = (g.1 : CantorSpace → ZMod p) (concatPrefix τ (fun _ ↦ 0)) := rfl

@[simp, grind =]
lemma gpLevelFinEquiv_symm_apply_coe (p n : ℕ) (f : CantorPrefix n → ZMod p) (ω : CantorSpace) :
    (((gpLevelFinEquiv p n).symm f : gpLevel p n).1 : CantorSpace → ZMod p) ω =
      f (projPrefix n ω) := rfl

lemma gpLevelFinEquiv_symm_comp_projPrefix {p n : ℕ} (g : gpLevel p n) :
    gpLevelFinEquiv p n g ∘ projPrefix n = (g.1 : CantorSpace → ZMod p) := by
  have h := (gpLevelFinEquiv p n).symm_apply_apply g
  funext ω; exact congrFun (congrArg (fun x : gpLevel p n ↦ (x.1 : CantorSpace → ZMod p)) h) ω

lemma gpLevelFinEquiv_apply_of_mem_cylinder {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    {τ : CantorPrefix n} {ω : CantorSpace} (hω : ω ∈ cylinder τ) :
    (g : CantorSpace → ZMod p) ω = gpLevelFinEquiv p n ⟨g, hg⟩ τ := by
  rw [mem_cylinder_iff] at hω
  have h := congrFun (gpLevelFinEquiv_symm_comp_projPrefix ⟨g, hg⟩) ω
  simpa [hω] using h.symm

/-- Finiteness of each finite level $G_p^{(n)}$ when `p ≠ 0`. -/
instance instFiniteGpLevel (p n : ℕ) [NeZero p] : Finite (gpLevel p n) :=
  Finite.of_equiv (CantorPrefix n → ZMod p) (gpLevelFinEquiv p n).toEquiv.symm

/-- Cardinality of $G_p^{(n)}$ is $p^{2^n}$. -/
theorem natCard_gpLevel (p n : ℕ) : Nat.card (gpLevel p n) = p ^ (2 ^ n) := by
  rw [Nat.card_congr (gpLevelFinEquiv p n).toEquiv]
  by_cases hp : p = 0
  · subst hp
    have hInf : Infinite (CantorPrefix n → ZMod 0) :=
      Infinite.of_injective (fun z _ ↦ z) fun _ _ hab ↦ congrFun hab (fun _ ↦ 0)
    simp [Nat.card_eq_zero_of_infinite]
  · have hNe : NeZero p := ⟨hp⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

/-- `Gp p` is nontrivial whenever `ZMod p` is nontrivial. -/
instance instNontrivialGp (p : ℕ) [Nontrivial (ZMod p)] : Nontrivial (Gp p) := by
  refine ⟨⟨constOne p, 0, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg (fun x : Gp p ↦ (x : CantorSpace → ZMod p)) h) (fun _ ↦ 0)
  simp at h0

/-! ### Explicit countable basis and isomorphism $G_p^{\oplus} \simeq G_p$ -/

/-- Explicit equivalence between `CantorPrefix n` and `Fin (2 ^ n)`. -/
def cantorPrefixEquivFin : (n : ℕ) → CantorPrefix n ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun τ ↦ Subsingleton.elim _ τ
      right_inv := fun k ↦ Fin.ext (Nat.lt_one_iff.mp k.isLt).symm }
  | n + 1 =>
    { toFun := fun τ ↦
        ⟨(τ 0).val + 2 * (cantorPrefixEquivFin n (Fin.tail τ)).val, by
          have h1 : (τ 0).val < 2 := (τ 0).isLt
          have h2 : (cantorPrefixEquivFin n (Fin.tail τ)).val < 2 ^ n :=
            (cantorPrefixEquivFin n (Fin.tail τ)).isLt
          rw [pow_succ']; omega⟩
      invFun := fun k ↦
        Fin.cons ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
          ((cantorPrefixEquivFin n).symm ⟨k.val / 2, by
            have hk : k.val < 2 * 2 ^ n := by simpa [pow_succ'] using k.isLt
            omega⟩)
      left_inv := fun τ ↦ by
        have h1 : (τ 0).val < 2 := (τ 0).isLt
        have h2 : (cantorPrefixEquivFin n (Fin.tail τ)).val < 2 ^ n :=
          (cantorPrefixEquivFin n (Fin.tail τ)).isLt
        have hmod :
            ((τ 0).val + 2 * (cantorPrefixEquivFin n (Fin.tail τ)).val) % 2 = (τ 0).val := by omega
        have hdiv :
            ((τ 0).val + 2 * (cantorPrefixEquivFin n (Fin.tail τ)).val) / 2 =
              (cantorPrefixEquivFin n (Fin.tail τ)).val := by omega
        funext i
        refine Fin.cases (Fin.ext hmod) (fun j ↦ ?_) i
        have hsub :
            (⟨((τ 0).val + 2 * (cantorPrefixEquivFin n (Fin.tail τ)).val) / 2, by omega⟩ :
              Fin (2 ^ n)) = cantorPrefixEquivFin n (Fin.tail τ) := Fin.ext hdiv
        simp [hsub, Fin.tail]
      right_inv := fun k ↦ by
        ext; simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]; omega }

@[instance_reducible]
private def encodableCantorPrefix (n : ℕ) : Encodable (CantorPrefix n) :=
  Encodable.ofEquiv (Fin (2 ^ n)) (cantorPrefixEquivFin n)

/-- Explicit bijection between the basis index type `Option (Σ n : ℕ, CantorPrefix n)` and `ℕ`. -/
@[no_expose]
def cantorBasisIndexEquiv : Option (Σ n : ℕ, CantorPrefix n) ≃ ℕ :=
  let _ : ∀ n : ℕ, Encodable (CantorPrefix n) := encodableCantorPrefix
  let _ : Infinite (Option (Σ n : ℕ, CantorPrefix n)) :=
    Infinite.of_injective (fun n ↦ some ⟨n, fun _ ↦ 0⟩) fun _ _ h ↦
      (Sigma.ext_iff.mp (Option.some.inj h)).1
  let _ : Denumerable (Option (Σ n : ℕ, CantorPrefix n)) := Denumerable.ofEncodableOfInfinite _
  Denumerable.eqv _

/-- Indicator function $\mathbf{1}_{[\tau]} \in G_p$ of the cylinder set `cylinder τ`. -/
def cylIndicator (p : ℕ) {n : ℕ} (τ : CantorPrefix n) : Gp p :=
  ⟨fun ω ↦ if projPrefix n ω = τ then 1 else 0,
    ⟨n, ⟨fun σ ↦ if σ = τ then 1 else 0, rfl⟩⟩⟩

lemma cylIndicator_def (p : ℕ) {n : ℕ} (τ : CantorPrefix n) :
    (cylIndicator p τ : CantorSpace → ZMod p) = fun ω ↦ if projPrefix n ω = τ then 1 else 0 :=
  rfl

@[simp, grind =]
lemma cylIndicator_apply (p : ℕ) {n : ℕ} (τ : CantorPrefix n) (ω : CantorSpace) :
    (cylIndicator p τ : CantorSpace → ZMod p) ω = if projPrefix n ω = τ then 1 else 0 := rfl

lemma cylIndicator_apply_of_mem {p n : ℕ} {τ : CantorPrefix n} {ω : CantorSpace}
    (hω : ω ∈ cylinder τ) : (cylIndicator p τ : CantorSpace → ZMod p) ω = 1 := by
  rw [mem_cylinder_iff] at hω; simp [hω]

lemma cylIndicator_apply_of_notMem {p n : ℕ} {τ : CantorPrefix n} {ω : CantorSpace}
    (hω : ω ∉ cylinder τ) : (cylIndicator p τ : CantorSpace → ZMod p) ω = 0 := by
  rw [mem_cylinder_iff] at hω; simp [hω]

lemma cylIndicator_mem_gpLevel (p : ℕ) {n : ℕ} (τ : CantorPrefix n) :
    cylIndicator p τ ∈ gpLevel p n :=
  ⟨fun σ ↦ if σ = τ then 1 else 0, rfl⟩

lemma eq_sum_cylIndicator_of_mem_gpLevel {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n) :
    g = ∑ τ : CantorPrefix n, gpLevelFinEquiv p n ⟨g, hg⟩ τ • cylIndicator p τ := by
  ext ω
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    cylIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact gpLevelFinEquiv_apply_of_mem_cylinder hg (mem_cylinder_iff _ _ |>.mpr rfl)

/-- Basis vector family on `Gp p` indexed by `Option (Σ n : ℕ, CantorPrefix n)`: `none ↦ 1`,
`some ⟨n, τ⟩ ↦ 1_{[τ · 0]}`. -/
def gpBasisVec (p : ℕ) : Option (Σ n : ℕ, CantorPrefix n) → Gp p
  | none => constOne p
  | some ⟨_, τ⟩ => cylIndicator p (snocBit τ 0)

lemma gpBasisVec_none (p : ℕ) : gpBasisVec p none = constOne p := rfl

lemma gpBasisVec_some (p n : ℕ) (τ : CantorPrefix n) :
    gpBasisVec p (some ⟨n, τ⟩) = cylIndicator p (snocBit τ 0) := rfl

lemma gpBasisVec_mem_gpLevel (p : ℕ) :
    ∀ i : Option (Σ n : ℕ, CantorPrefix n),
      gpBasisVec p i ∈ gpLevel p (Option.elim i 0 (fun x ↦ x.1 + 1))
  | none => constOne_mem_gpLevel p 0
  | some ⟨_, τ⟩ => cylIndicator_mem_gpLevel p (snocBit τ 0)

/-- Dual coordinate linear functional on `Gp p` associated with each basis index. -/
def gpBasisCoord (p : ℕ) : Option (Σ n : ℕ, CantorPrefix n) → (Gp p →ₗ[ZMod p] ZMod p)
  | none =>
    { toFun := fun g ↦ (g : CantorSpace → ZMod p) (fun _ ↦ 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | some ⟨_, τ⟩ =>
    { toFun := fun g ↦
        (g : CantorSpace → ZMod p) (concatPrefix (snocBit τ 0) (fun _ ↦ 1)) -
          (g : CantorSpace → ZMod p) (concatPrefix (snocBit τ 1) (fun _ ↦ 1))
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }

lemma gpBasisCoord_none_apply (p : ℕ) (g : Gp p) :
    gpBasisCoord p none g = (g : CantorSpace → ZMod p) (fun _ ↦ 1) := rfl

lemma gpBasisCoord_some_apply (p n : ℕ) (τ : CantorPrefix n) (g : Gp p) :
    gpBasisCoord p (some ⟨n, τ⟩) g =
      (g : CantorSpace → ZMod p) (concatPrefix (snocBit τ 0) (fun _ ↦ 1)) -
        (g : CantorSpace → ZMod p) (concatPrefix (snocBit τ 1) (fun _ ↦ 1)) := rfl

private lemma projPrefix_snocBit_agree {N n : ℕ} (hNn : N ≤ n) (τ : CantorPrefix n) :
    projPrefix N (concatPrefix (snocBit τ 0) (fun _ ↦ 1)) =
      projPrefix N (concatPrefix (snocBit τ 1) (fun _ ↦ 1)) := by
  funext k
  have hk : k.1 < n := Nat.lt_of_lt_of_le k.isLt hNn
  have hk1 : k.1 < n + 1 := Nat.lt_succ_of_lt hk
  have hcast : (⟨k.1, hk1⟩ : Fin (n + 1)) = Fin.castSucc ⟨k.1, hk⟩ := rfl
  simp only [projPrefix_apply, concatPrefix_lt _ _ hk1, hcast, snocBit_castSucc]

private lemma gpBasisCoord_gpBasisVec_self (p : ℕ) (i : Option (Σ n : ℕ, CantorPrefix n)) :
    gpBasisCoord p i (gpBasisVec p i) = 1 := by
  cases i with
  | none => rfl
  | some x =>
    rcases x with ⟨n, τ⟩
    have hne : snocBit τ 1 ≠ snocBit τ 0 := snocBit_ne_of_ne_bit τ τ (by decide)
    simp [gpBasisCoord_some_apply, gpBasisVec_some, hne]

private lemma gpBasisCoord_gpBasisVec_of_ne (p : ℕ)
    {i j : Option (Σ n : ℕ, CantorPrefix n)} (hij : i ≠ j) :
    gpBasisCoord p i (gpBasisVec p j) = 0 := by
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some y =>
      rcases y with ⟨m, σ⟩
      have hne : projPrefix (m + 1) (fun _ ↦ 1) ≠ snocBit σ 0 := by
        intro h; simpa using congrFun h (Fin.last m)
      simp [gpBasisCoord_none_apply, gpBasisVec_some, hne]
  | some x =>
    rcases x with ⟨n, τ⟩
    cases j with
    | none => simp [gpBasisCoord_some_apply, gpBasisVec_none]
    | some y =>
      rcases y with ⟨m, σ⟩
      have hxy : (⟨n, τ⟩ : Σ k, CantorPrefix k) ≠ ⟨m, σ⟩ := fun h ↦ hij (congrArg some h)
      let ω₀ : CantorSpace := concatPrefix (snocBit τ 0) (fun _ ↦ 1)
      let ω₁ : CantorSpace := concatPrefix (snocBit τ 1) (fun _ ↦ 1)
      change (cylIndicator p (snocBit σ 0) : CantorSpace → ZMod p) ω₀ -
        (cylIndicator p (snocBit σ 0) : CantorSpace → ZMod p) ω₁ = 0
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hproj := projPrefix_snocBit_agree (Nat.succ_le_of_lt hmn) τ
        simp [cylIndicator_apply, ω₀, ω₁, hproj]
      · have hτσ : τ ≠ σ := fun h ↦ hxy (by subst h; rfl)
        have h0 : projPrefix (m + 1) ω₀ ≠ snocBit σ 0 := fun h ↦ hτσ <| funext fun k ↦ by
          have hk := congrFun h k.castSucc
          rw [projPrefix_apply, snocBit_castSucc] at hk
          dsimp only [ω₀] at hk
          rw [Fin.val_castSucc, concatPrefix_lt _ _ (Nat.lt_succ_of_lt k.isLt)] at hk
          exact (snocBit_castSucc τ 0 k).symm.trans hk
        have h1 : projPrefix (m + 1) ω₁ ≠ snocBit σ 0 := fun h ↦ hτσ <| funext fun k ↦ by
          have hk := congrFun h k.castSucc
          rw [projPrefix_apply, snocBit_castSucc] at hk
          dsimp only [ω₁] at hk
          rw [Fin.val_castSucc, concatPrefix_lt _ _ (Nat.lt_succ_of_lt k.isLt)] at hk
          exact (snocBit_castSucc τ 1 k).symm.trans hk
        simp [cylIndicator_apply, h0, h1]
      · have hm0 : ω₀ m = 1 := concatPrefix_ge _ _ hnm
        have hm1 : ω₁ m = 1 := concatPrefix_ge _ _ hnm
        have h0 : projPrefix (m + 1) ω₀ ≠ snocBit σ 0 := fun h ↦ by
          have hlast := congrFun h (Fin.last m); simp [projPrefix_apply, hm0] at hlast
        have h1 : projPrefix (m + 1) ω₁ ≠ snocBit σ 0 := fun h ↦ by
          have hlast := congrFun h (Fin.last m); simp [projPrefix_apply, hm1] at hlast
        simp [cylIndicator_apply, h0, h1]

private lemma gpBasisCoord_eq_zero_of_mem_gpLevel {p N n : ℕ} (hNn : N ≤ n)
    (τ : CantorPrefix n) {g : Gp p} (hg : g ∈ gpLevel p N) :
    gpBasisCoord p (some ⟨n, τ⟩) g = 0 := by
  have heq := (mem_gpLevel_iff_const p N g).mp hg _ _ (projPrefix_snocBit_agree hNn τ)
  simp [gpBasisCoord_some_apply, heq]

private lemma gp_eq_sum_gpBasisCoord (p : ℕ) :
    ∀ (N : ℕ) (g : Gp p), g ∈ gpLevel p N →
      g = gpBasisCoord p none g • gpBasisVec p none +
        ∑ k ∈ Finset.range N, ∑ τ : CantorPrefix k,
          gpBasisCoord p (some ⟨k, τ⟩) g • gpBasisVec p (some ⟨k, τ⟩)
  | 0, g, hg => by
    obtain ⟨x, rfl⟩ := (mem_gpLevel_zero_iff p g).mp hg
    ext ω; simp [gpBasisCoord_none_apply, gpBasisVec_none]
  | N + 1, g, hg => by
    let h : Gp p :=
      ∑ τ : CantorPrefix N, gpBasisCoord p (some ⟨N, τ⟩) g • gpBasisVec p (some ⟨N, τ⟩)
    have huniq (ω : CantorSpace) (τ : CantorPrefix N) :
        projPrefix (N + 1) ω = snocBit τ 0 ↔ τ = projPrefix N ω ∧ ω N = 0 := by
      constructor
      · intro heq
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · simpa [projPrefix_apply] using (congrFun heq i.castSucc).symm
        · simpa [projPrefix_apply] using congrFun heq (Fin.last N)
      · rintro ⟨rfl, hN⟩
        funext i
        refine Fin.lastCases (by simpa [projPrefix_apply] using hN) (fun j ↦ by simp) i
    have h_apply (ω : CantorSpace) :
        (h : CantorSpace → ZMod p) ω =
          if ω N = 0 then gpBasisCoord p (some ⟨N, projPrefix N ω⟩) g else 0 := by
      simp only [h, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        gpBasisVec_some, cylIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hN : ω N = 0
      · rw [ite_eq_left hN, Finset.sum_eq_single (projPrefix N ω)]
        · rw [ite_eq_left ((huniq ω (projPrefix N ω)).mpr ⟨rfl, hN⟩)]
        · intro τ _ hτ; exact ite_eq_right fun hc ↦ hτ ((huniq ω τ).mp hc).1
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [ite_eq_right hN]
        exact Finset.sum_eq_zero fun τ _ ↦ ite_eq_right fun hc ↦ hN ((huniq ω τ).mp hc).2
    have hg_sub : g - h ∈ gpLevel p N := by
      rw [mem_gpLevel_iff_const]
      intro ω₁ ω₂ h12
      have hval (ω : CantorSpace) :
          ((g - h : Gp p) : CantorSpace → ZMod p) ω =
            (g : CantorSpace → ZMod p) (concatPrefix (snocBit (projPrefix N ω) 1) (fun _ ↦ 1)) := by
        rw [Submodule.coe_sub, Pi.sub_apply, h_apply]
        by_cases hN : ω N = 0
        · rw [ite_eq_left hN, gpBasisCoord_some_apply]
          have hproj0 : projPrefix (N + 1) ω =
              projPrefix (N + 1) (concatPrefix (snocBit (projPrefix N ω) 0) (fun _ ↦ 1)) := by
            rw [projPrefix_concatPrefix, (huniq ω (projPrefix N ω)).mpr ⟨rfl, hN⟩]
          rw [(mem_gpLevel_iff_const p (N + 1) g).mp hg _ _ hproj0]; ring
        · have hN1 : ω N = 1 := by
            have hlt : (ω N).val < 2 := (ω N).isLt
            have hne : (ω N).val ≠ 0 := fun hz ↦ hN (Fin.ext hz)
            exact Fin.ext (by omega)
          rw [ite_eq_right hN, sub_zero]
          have hproj1 : projPrefix (N + 1) ω =
              projPrefix (N + 1) (concatPrefix (snocBit (projPrefix N ω) 1) (fun _ ↦ 1)) := by
            rw [projPrefix_concatPrefix]
            funext i
            refine Fin.lastCases (by simpa [projPrefix_apply] using hN1) (fun j ↦ by simp) i
          exact (mem_gpLevel_iff_const p (N + 1) g).mp hg _ _ hproj1
      rw [hval ω₁, hval ω₂, h12]
    have ih := gp_eq_sum_gpBasisCoord p N (g - h) hg_sub
    have hc_none : gpBasisCoord p none h = 0 := by
      simp only [h, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun τ _ ↦ by
        rw [gpBasisCoord_gpBasisVec_of_ne p (by simp), mul_zero]
    have hc_lt (k : ℕ) (hk : k ∈ Finset.range N) (σ : CantorPrefix k) :
        gpBasisCoord p (some ⟨k, σ⟩) h = 0 := by
      simp only [h, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      have hne : (some ⟨k, σ⟩ : Option (Σ m, CantorPrefix m)) ≠ some ⟨N, τ⟩ := fun heq ↦
        Nat.ne_of_lt (Finset.mem_range.mp hk) (Sigma.ext_iff.mp (Option.some.inj heq)).1
      rw [gpBasisCoord_gpBasisVec_of_ne p hne, mul_zero]
    have hsub_none : gpBasisCoord p none (g - h) = gpBasisCoord p none g := by
      rw [map_sub, hc_none, sub_zero]
    have hsub_lt :
        ∑ k ∈ Finset.range N, ∑ σ : CantorPrefix k,
          gpBasisCoord p (some ⟨k, σ⟩) (g - h) • gpBasisVec p (some ⟨k, σ⟩) =
        ∑ k ∈ Finset.range N, ∑ σ : CantorPrefix k,
          gpBasisCoord p (some ⟨k, σ⟩) g • gpBasisVec p (some ⟨k, σ⟩) :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun σ _ ↦ by
        rw [map_sub, hc_lt k hk σ, sub_zero]
    calc
      g = (g - h) + h := (sub_add_cancel g h).symm
      _ = gpBasisCoord p none g • gpBasisVec p none +
            (∑ k ∈ Finset.range N, ∑ σ : CantorPrefix k,
              gpBasisCoord p (some ⟨k, σ⟩) g • gpBasisVec p (some ⟨k, σ⟩)) + h := by
        rw [ih, hsub_none, hsub_lt]
      _ = gpBasisCoord p none g • gpBasisVec p none +
            ∑ k ∈ Finset.range (N + 1), ∑ τ : CantorPrefix k,
              gpBasisCoord p (some ⟨k, τ⟩) g • gpBasisVec p (some ⟨k, τ⟩) := by
        rw [Finset.sum_range_succ, add_assoc]

private def toDirectSumAt (p N : ℕ) (g : Gp p) : GpDirectSum p :=
  DirectSum.lof (ZMod p) ℕ _ (cantorBasisIndexEquiv none) (gpBasisCoord p none g) +
    ∑ k ∈ Finset.range N, ∑ τ : CantorPrefix k,
      DirectSum.lof (ZMod p) ℕ _ (cantorBasisIndexEquiv (some ⟨k, τ⟩))
        (gpBasisCoord p (some ⟨k, τ⟩) g)

private lemma toDirectSumAt_eq_of_le {p M N : ℕ} (hMN : M ≤ N) {g : Gp p}
    (hg : g ∈ gpLevel p M) : toDirectSumAt p M g = toDirectSumAt p N g := by
  simp only [toDirectSumAt]
  congr 1
  refine Finset.sum_subset (Finset.range_mono hMN) fun k _ hkn ↦ ?_
  have hMk : M ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hkn)
  exact Finset.sum_eq_zero fun τ _ ↦ by
    rw [gpBasisCoord_eq_zero_of_mem_gpLevel hMk τ hg, map_zero]

private lemma toDirectSumAt_eq_of_mem {p M N : ℕ} {g : Gp p}
    (hM : g ∈ gpLevel p M) (hN : g ∈ gpLevel p N) :
    toDirectSumAt p M g = toDirectSumAt p N g :=
  (toDirectSumAt_eq_of_le (le_max_left M N) hM).trans
    (toDirectSumAt_eq_of_le (le_max_right M N) hN).symm

private noncomputable def gpDirectSumToGp (p : ℕ) : GpDirectSum p →ₗ[ZMod p] Gp p :=
  DirectSum.toModule (ZMod p) ℕ (Gp p) fun k ↦
    (LinearMap.id (R := ZMod p) (M := ZMod p)).smulRight
      (gpBasisVec p (cantorBasisIndexEquiv.symm k))

private noncomputable def gpToDirectSum (p : ℕ) : Gp p →ₗ[ZMod p] GpDirectSum p where
  toFun g := toDirectSumAt p (Classical.choose g.2) g
  map_add' g₁ g₂ := by
    let N := max (Classical.choose g₁.2)
      (max (Classical.choose g₂.2) (Classical.choose (g₁ + g₂).2))
    have h1 : g₁ ∈ gpLevel p N := gpLevel_mono (le_max_left _ _) (Classical.choose_spec g₁.2)
    have h2 : g₂ ∈ gpLevel p N :=
      gpLevel_mono (le_trans (le_max_left _ _) (le_max_right _ _)) (Classical.choose_spec g₂.2)
    have h12 : g₁ + g₂ ∈ gpLevel p N :=
      gpLevel_mono (le_trans (le_max_right _ _) (le_max_right _ _))
        (Classical.choose_spec (g₁ + g₂).2)
    rw [toDirectSumAt_eq_of_mem (Classical.choose_spec (g₁ + g₂).2) h12,
      toDirectSumAt_eq_of_mem (Classical.choose_spec g₁.2) h1,
      toDirectSumAt_eq_of_mem (Classical.choose_spec g₂.2) h2]
    simp only [toDirectSumAt, map_add, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c g := by
    let N := max (Classical.choose g.2) (Classical.choose (c • g).2)
    have hg : g ∈ gpLevel p N := gpLevel_mono (le_max_left _ _) (Classical.choose_spec g.2)
    have hcg : c • g ∈ gpLevel p N :=
      gpLevel_mono (le_max_right _ _) (Classical.choose_spec (c • g).2)
    rw [toDirectSumAt_eq_of_mem (Classical.choose_spec (c • g).2) hcg,
      toDirectSumAt_eq_of_mem (Classical.choose_spec g.2) hg]
    simp only [toDirectSumAt, map_smul, Finset.smul_sum, RingHom.id_apply, smul_add]

private lemma gpToDirectSum_comp_gpDirectSumToGp (p : ℕ) :
    (gpToDirectSum p).comp (gpDirectSumToGp p) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro k
  refine LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, gpDirectSumToGp, DirectSum.toModule_lof,
    LinearMap.smulRight_apply]
  rcases hi : cantorBasisIndexEquiv.symm k with _ | ⟨n, τ⟩
  · have hk : k = cantorBasisIndexEquiv none := by
      rw [← cantorBasisIndexEquiv.apply_symm_apply k, hi]
    have hmem : c • gpBasisVec p none ∈ gpLevel p 0 :=
      (gpLevel p 0).smul_mem c (gpBasisVec_mem_gpLevel p none)
    have hN : c • gpBasisVec p none ∈ gpLevel p (Classical.choose (c • gpBasisVec p none).2) :=
      Classical.choose_spec (c • gpBasisVec p none).2
    change toDirectSumAt p (Classical.choose (c • gpBasisVec p none).2) (c • gpBasisVec p none) =
      DirectSum.lof (ZMod p) ℕ _ k c
    rw [toDirectSumAt_eq_of_mem hN hmem]
    simp [toDirectSumAt, hk, gpBasisCoord_gpBasisVec_self]
  · have hk : k = cantorBasisIndexEquiv (some ⟨n, τ⟩) := by
      rw [← cantorBasisIndexEquiv.apply_symm_apply k, hi]
    have hmem : c • gpBasisVec p (some ⟨n, τ⟩) ∈ gpLevel p (n + 1) :=
      (gpLevel p (n + 1)).smul_mem c (gpBasisVec_mem_gpLevel p (some ⟨n, τ⟩))
    have hN : c • gpBasisVec p (some ⟨n, τ⟩) ∈
        gpLevel p (Classical.choose (c • gpBasisVec p (some ⟨n, τ⟩)).2) :=
      Classical.choose_spec (c • gpBasisVec p (some ⟨n, τ⟩)).2
    change toDirectSumAt p (Classical.choose (c • gpBasisVec p (some ⟨n, τ⟩)).2)
        (c • gpBasisVec p (some ⟨n, τ⟩)) = DirectSum.lof (ZMod p) ℕ _ k c
    rw [toDirectSumAt_eq_of_mem hN hmem]
    have hnone : gpBasisCoord p none (gpBasisVec p (some ⟨n, τ⟩)) = 0 :=
      gpBasisCoord_gpBasisVec_of_ne p (by simp)
    simp only [toDirectSumAt, map_smul, smul_eq_mul, hnone, mul_zero, map_zero, zero_add]
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single τ]
      · rw [gpBasisCoord_gpBasisVec_self, mul_one, ← hk]
      · intro σ _ hστ
        have hne : (some ⟨n, σ⟩ : Option (Σ m, CantorPrefix m)) ≠ some ⟨n, τ⟩ := by
          intro heq; exact hστ (eq_of_heq (Sigma.ext_iff.mp (Option.some.inj heq)).2)
        rw [gpBasisCoord_gpBasisVec_of_ne p hne, mul_zero, map_zero]
      · intro hτ; exact (hτ (Finset.mem_univ τ)).elim
    · intro m _ hmn
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hne : (some ⟨m, σ⟩ : Option (Σ r, CantorPrefix r)) ≠ some ⟨n, τ⟩ := by
        intro heq; exact hmn (Sigma.ext_iff.mp (Option.some.inj heq)).1
      rw [gpBasisCoord_gpBasisVec_of_ne p hne, mul_zero, map_zero]
    · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private lemma gpDirectSumToGp_comp_gpToDirectSum (p : ℕ) :
    (gpDirectSumToGp p).comp (gpToDirectSum p) = LinearMap.id := by
  refine LinearMap.ext fun g ↦ ?_
  change gpDirectSumToGp p (toDirectSumAt p (Classical.choose g.2) g) = g
  simp only [toDirectSumAt, gpDirectSumToGp, map_add, map_sum, DirectSum.toModule_lof,
    LinearMap.smulRight_apply, LinearMap.id_apply, Equiv.symm_apply_apply]
  exact (gp_eq_sum_gpBasisCoord p (Classical.choose g.2) g (Classical.choose_spec g.2)).symm

/-- Explicit $\mathbb{Z}/p\mathbb{Z}$-linear isomorphism between `GpDirectSum p` and `Gp p`
via the countable basis `{constOne} ∪ {1_{[τ · 0]}}`. -/
@[no_expose]
noncomputable def gpDirectSumEquivGp (p : ℕ) : GpDirectSum p ≃ₗ[ZMod p] Gp p :=
  LinearEquiv.ofLinearMap (gpDirectSumToGp p) (gpToDirectSum p)
    (gpDirectSumToGp_comp_gpToDirectSum p) (gpToDirectSum_comp_gpDirectSumToGp p)

/-- Explicit additive group isomorphism between `GpDirectSum p` and `Gp p`. -/
@[no_expose]
noncomputable def gpDirectSumAddEquivGp (p : ℕ) : GpDirectSum p ≃+ Gp p :=
  (gpDirectSumEquivGp p).toAddEquiv

@[simp]
lemma gpDirectSumEquivGp_lof (p : ℕ) (k : ℕ) (c : ZMod p) :
    gpDirectSumEquivGp p (DirectSum.lof (ZMod p) ℕ _ k c) =
      c • gpBasisVec p (cantorBasisIndexEquiv.symm k) := by
  change gpDirectSumToGp p (DirectSum.lof (ZMod p) ℕ _ k c) = _
  simp [gpDirectSumToGp]

/-- Explicit countable $\mathbb{Z}/p\mathbb{Z}$-basis `{constOne} ∪ {1_{[τ · 0]}}` of `Gp p`. -/
@[no_expose]
noncomputable def gpBasis (p : ℕ) :
    Module.Basis (Option (Σ n : ℕ, CantorPrefix n)) (ZMod p) (Gp p) :=
  Module.Basis.ofRepr
    (((gpDirectSumEquivGp p).symm.trans
      (finsuppLEquivDirectSum (ZMod p) (ZMod p) ℕ).symm).trans
      (Finsupp.domLCongr (R := ZMod p) (M := ZMod p) cantorBasisIndexEquiv.symm))

@[simp]
lemma gpBasis_apply (p : ℕ) (i : Option (Σ n : ℕ, CantorPrefix n)) :
    gpBasis p i = gpBasisVec p i := by
  change (gpDirectSumEquivGp p)
    ((finsuppLEquivDirectSum (ZMod p) (ZMod p) ℕ)
      ((Finsupp.domLCongr (R := ZMod p) (M := ZMod p) cantorBasisIndexEquiv)
        (Finsupp.single i (1 : ZMod p)))) = gpBasisVec p i
  rw [Finsupp.domLCongr_single, finsuppLEquivDirectSum_single, gpDirectSumEquivGp_lof,
    Equiv.symm_apply_apply, one_smul]

/-- Countability of the direct-sum presentation `GpDirectSum p`. -/
theorem countable_gpDirectSum (p : ℕ) : Countable (GpDirectSum p) := by
  have hZ : Countable (ZMod p) := by
    match p with
    | 0 => exact (inferInstance : Countable ℤ)
    | n + 1 => exact (inferInstance : Countable (Fin (n + 1)))
  exact @instCountableDFinsupp ℕ (fun _ ↦ ZMod p) _ _ fun _ ↦ hZ

/-- Countability of `Gp p`. -/
instance instCountableGp (p : ℕ) : Countable (Gp p) :=
  have _ : Countable (GpDirectSum p) := countable_gpDirectSum p
  Countable.of_equiv (GpDirectSum p) (gpDirectSumEquivGp p).toEquiv

/-- Infiniteness of `GpDirectSum p` whenever `ZMod p` is nontrivial. -/
theorem infinite_gpDirectSum (p : ℕ) [Nontrivial (ZMod p)] : Infinite (GpDirectSum p) := by
  refine Infinite.of_injective (fun n ↦ DirectSum.of (fun _ ↦ ZMod p) n 1) fun m n h ↦ ?_
  by_contra hmn
  have hm := DFunLike.congr_fun h m
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne n m 1 hmn] at hm
  exact one_ne_zero hm

/-- Infiniteness of `Gp p` whenever `ZMod p` is nontrivial. -/
instance instInfiniteGp (p : ℕ) [Nontrivial (ZMod p)] : Infinite (Gp p) :=
  (Equiv.infinite_iff (gpDirectSumEquivGp p).toEquiv).mp (infinite_gpDirectSum p)

/-! ### Cylinder content $|E|_n$ (Section 3.3) -/

/-- The scale-`n` cylinder content $|E|_n = |\{\tau \in \Omega_n : [\tau] \subseteq E\}|$. -/
noncomputable def cylContent (n : ℕ) (E : Set CantorSpace) : ℕ := by
  classical
  exact (Finset.univ.filter (fun τ : CantorPrefix n ↦ cylinder τ ⊆ E)).card

lemma cylContent_def (n : ℕ) (E : Set CantorSpace)
    [DecidablePred (fun τ : CantorPrefix n ↦ cylinder τ ⊆ E)] :
    cylContent n E = (Finset.univ.filter (fun τ : CantorPrefix n ↦ cylinder τ ⊆ E)).card := by
  classical
  unfold cylContent
  congr 1
  ext τ
  simp

lemma cylContent_mono {n : ℕ} {E₁ E₂ : Set CantorSpace} (h : E₁ ⊆ E₂) :
    cylContent n E₁ ≤ cylContent n E₂ := by
  classical
  rw [cylContent_def, cylContent_def]
  exact Finset.card_le_card fun τ hτ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact hτ.trans h

@[simp]
lemma cylContent_empty (n : ℕ) : cylContent n ∅ = 0 := by
  classical
  rw [cylContent_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hsub
  obtain ⟨ω, hω⟩ := cylinder_nonempty τ
  exact hsub hω

@[simp]
lemma cylContent_univ (n : ℕ) : cylContent n Set.univ = 2 ^ n := by
  classical
  rw [cylContent_def, Finset.filter_true_of_mem (fun _ _ ↦ Set.subset_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

@[simp]
lemma cylContent_cylinder_self {n : ℕ} (τ : CantorPrefix n) : cylContent n (cylinder τ) = 1 := by
  classical
  rw [cylContent_def]
  have hfilt : Finset.univ.filter (fun σ : CantorPrefix n ↦ cylinder σ ⊆ cylinder τ) = {τ} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsub
      obtain ⟨ω, hω⟩ := cylinder_nonempty σ
      have hωτ := hsub hω
      rw [mem_cylinder_iff] at hω hωτ
      exact hω.symm.trans hωτ
    · rintro rfl; exact Set.Subset.rfl
  rw [hfilt, Finset.card_singleton]

/-- Scale-`n` cylinder content $|E|_n$ equals `Nat.card {τ : CantorPrefix n // cylinder τ ⊆ E}`.
-/
theorem cylContent_eq_natCard (n : ℕ) (E : Set CantorSpace) :
    cylContent n E = Nat.card {τ : CantorPrefix n // cylinder τ ⊆ E} := by
  classical
  rw [cylContent_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Scale-`n` cylinder content $|E|_n$ is bounded by $2^n$ for every $E \subseteq \Omega$. -/
theorem cylContent_le_two_pow (n : ℕ) (E : Set CantorSpace) : cylContent n E ≤ 2 ^ n :=
  (cylContent_mono (Set.subset_univ E)).trans_eq (cylContent_univ n)

lemma cylinder_subset_preimage_iff {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    (S : Set (ZMod p)) (τ : CantorPrefix n) :
    cylinder τ ⊆ (g : CantorSpace → ZMod p) ⁻¹' S ↔ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ S := by
  constructor
  · intro hsub
    rw [gpLevelFinEquiv_apply]
    exact hsub (concatPrefix_mem_cylinder_self τ (fun _ ↦ 0))
  · intro hmem ω hω
    change (g : CantorSpace → ZMod p) ω ∈ S
    rwa [gpLevelFinEquiv_apply_of_mem_cylinder hg hω]

/-- For `g ∈ gpLevel p n` and `S : Set (ZMod p)`, $|g^{-1}(S)|_n = |\tilde{g}^{-1}(S)|$. -/
theorem cylContent_preimage_eq {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n) (S : Set (ZMod p))
    [DecidablePred (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ S)] :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' S) =
      (Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ S)).card := by
  classical
  rw [cylContent_def]
  congr 1
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact cylinder_subset_preimage_iff hg S τ

/-- `Nat.card` form of `cylContent_preimage_eq` requiring no `DecidablePred` instance. -/
theorem cylContent_preimage_eq_natCard {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    (S : Set (ZMod p)) :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' S) =
      Nat.card {τ : CantorPrefix n // gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ S} := by
  classical
  rw [cylContent_preimage_eq hg S, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Singleton specialization of `cylContent_preimage_eq`: $|g^{-1}(x)|_n = |\tilde{g}^{-1}(x)|$. -/
theorem cylContent_preimage_singleton_eq {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    (x : ZMod p) :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' {x}) =
      (Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ = x)).card :=
  cylContent_preimage_eq hg {x}

/-- Level-`n` content of $\{ω \mid g(ω) \neq x\}$ equals
$|\{\tau \in \Omega_n \mid \tilde{g}(\tau) \neq x\}|$. -/
theorem cylContent_preimage_ne_eq {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n) (x : ZMod p) :
    cylContent n {ω : CantorSpace | (g : CantorSpace → ZMod p) ω ≠ x} =
      (Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ≠ x)).card :=
  cylContent_preimage_eq hg {y : ZMod p | y ≠ x}

/-- Finite additivity of $|g^{-1}(\cdot)|_n$ on disjoint subsets of $\mathbb{Z}/p\mathbb{Z}$ for
`g ∈ gpLevel p n`. -/
theorem cylContent_preimage_union {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    {A B : Set (ZMod p)} (hAB : Disjoint A B) :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' A ∪ (g : CantorSpace → ZMod p) ⁻¹' B) =
      cylContent n ((g : CantorSpace → ZMod p) ⁻¹' A) +
        cylContent n ((g : CantorSpace → ZMod p) ⁻¹' B) := by
  classical
  rw [← Set.preimage_union, cylContent_preimage_eq hg (A ∪ B),
    cylContent_preimage_eq hg A, cylContent_preimage_eq hg B]
  have hunion :
      Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ A ∪ B) =
        Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ A) ∪
          Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ B) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_union]
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ A))
        (Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨g, hg⟩ τ ∈ B)) := by
    rw [Finset.disjoint_left]
    intro τ hA hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact Set.disjoint_left.mp hAB hA hB
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Complement law for `cylContent` of preimages under `g ∈ gpLevel p n`. -/
theorem cylContent_preimage_compl {p n : ℕ} {g : Gp p} (hg : g ∈ gpLevel p n)
    (S : Set (ZMod p)) :
    cylContent n ((g : CantorSpace → ZMod p) ⁻¹' Sᶜ) +
      cylContent n ((g : CantorSpace → ZMod p) ⁻¹' S) = 2 ^ n := by
  have h := cylContent_preimage_union hg (disjoint_compl_left : Disjoint Sᶜ S)
  rw [← Set.preimage_union, Set.compl_union_self, Set.preimage_univ, cylContent_univ] at h
  exact h.symm

/-! ### Cylinder restrictions $g_\tau$ and splitting identification (Section 3.2) -/

private lemma projPrefix_concatPrefix_eq_of_sub {m n : ℕ} (τ : CantorPrefix m)
    {ω₁ ω₂ : CantorSpace} (hω : projPrefix (n - m) ω₁ = projPrefix (n - m) ω₂) :
    projPrefix n (concatPrefix τ ω₁) = projPrefix n (concatPrefix τ ω₂) := by
  funext i
  by_cases him : i.1 < m
  · simp [projPrefix_apply, concatPrefix_lt _ _ him]
  · have hmi : m ≤ i.1 := Nat.le_of_not_lt him
    have hik : i.1 - m < n - m := Nat.sub_lt_sub_right hmi i.isLt
    have h' := congrFun hω ⟨i.1 - m, hik⟩
    simpa [projPrefix_apply, concatPrefix_ge _ _ hmi] using h'

/-- Restriction $g|_\tau \in G_p$ defined by $g|_\tau(\omega) = g(\tau\omega)$. -/
def restrictCyl {p m : ℕ} (τ : CantorPrefix m) : Gp p →ₗ[ZMod p] Gp p where
  toFun g :=
    ⟨fun ω ↦ (g : CantorSpace → ZMod p) (concatPrefix τ ω), by
      obtain ⟨n, hn⟩ := g.2
      refine ⟨n - m, ?_⟩
      rw [gpLevelPred_iff_const]
      intro ω₁ ω₂ hω
      exact gpLevelPred_iff_const.mp hn _ _ (projPrefix_concatPrefix_eq_of_sub τ hω)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma restrictCyl_apply {p m : ℕ} (τ : CantorPrefix m) (g : Gp p) (ω : CantorSpace) :
    (restrictCyl τ g : CantorSpace → ZMod p) ω =
      (g : CantorSpace → ZMod p) (concatPrefix τ ω) := rfl

/-- Restricting a level-`n` function to a length-`m` cylinder produces a level-`n - m` function. -/
theorem restrictCyl_mem_gpLevel {p m n : ℕ} (τ : CantorPrefix m) {g : Gp p}
    (hg : g ∈ gpLevel p n) : restrictCyl τ g ∈ gpLevel p (n - m) := by
  rw [mem_gpLevel_iff_const]
  intro ω₁ ω₂ hω
  exact (mem_gpLevel_iff_const p n g).mp hg _ _ (projPrefix_concatPrefix_eq_of_sub τ hω)

/-- Restricting a level-`m + k` function to a length-`m` cylinder yields a level-`k` function. -/
theorem restrictCyl_mem_gpLevel_add {p m k : ℕ} (τ : CantorPrefix m) {g : Gp p}
    (hg : g ∈ gpLevel p (m + k)) : restrictCyl τ g ∈ gpLevel p k := by
  simpa [Nat.add_sub_cancel_left] using restrictCyl_mem_gpLevel τ hg

@[simp]
lemma restrictCyl_constFn {p m : ℕ} (τ : CantorPrefix m) (x : ZMod p) :
    restrictCyl τ (constFn p x) = constFn p x := by ext ω; simp

@[simp]
lemma restrictCyl_constOne {p m : ℕ} (τ : CantorPrefix m) :
    restrictCyl τ (constOne p) = constOne p := restrictCyl_constFn τ 1

/-- Successive cylinder restrictions satisfy $(g|_\tau)|_\sigma = g|_{\tau\sigma}$. -/
theorem restrictCyl_concatFin {p m k : ℕ} (τ : CantorPrefix m) (σ : CantorPrefix k) (g : Gp p) :
    restrictCyl σ (restrictCyl τ g) = restrictCyl (concatFin τ σ) g := by
  ext ω; simp [concatPrefix_concatFin]

/-- Restricting a level-`m` function to a length-`m` cylinder `τ` gives the constant function
$\tilde{g}(\tau)\mathbf{1}$. -/
theorem restrictCyl_gpLevel_eq_constFn {p m : ℕ} (τ : CantorPrefix m) {g : Gp p}
    (hg : g ∈ gpLevel p m) :
    restrictCyl τ g = constFn p (gpLevelFinEquiv p m ⟨g, hg⟩ τ) := by
  ext ω
  rw [restrictCyl_apply, constFn_apply,
    gpLevelFinEquiv_apply_of_mem_cylinder hg (concatPrefix_mem_cylinder_self τ ω)]

private lemma projPrefix_add_split_eq {m k : ℕ} {ω₁ ω₂ : CantorSpace}
    (h : projPrefix (m + k) ω₁ = projPrefix (m + k) ω₂) :
    projPrefix m ω₁ = projPrefix m ω₂ ∧
      projPrefix k (fun j ↦ ω₁ (m + j)) = projPrefix k (fun j ↦ ω₂ (m + j)) := by
  constructor <;> funext i
  · simpa [projPrefix_apply] using congrFun h (Fin.castAdd k i)
  · simpa [projPrefix_apply] using congrFun h (Fin.natAdd m i)

/-- Splitting isomorphism identifying $G_p^{(m+k)}$ with $\Omega_m \to G_p^{(k)}$ via
`g ↦ (fun τ ↦ g|_τ)`. -/
def gpLevelSplitEquiv (p m k : ℕ) :
    gpLevel p (m + k) ≃ₗ[ZMod p] (CantorPrefix m → gpLevel p k) where
  toFun g τ := ⟨restrictCyl τ g.1, restrictCyl_mem_gpLevel_add τ g.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun h :=
    ⟨⟨fun ω ↦ ((h (projPrefix m ω)).1 : CantorSpace → ZMod p) (fun j ↦ ω (m + j)), by
      refine ⟨m + k, ?_⟩
      rw [gpLevelPred_iff_const]
      intro ω₁ ω₂ h12
      obtain ⟨hm, hk⟩ := projPrefix_add_split_eq h12
      rw [hm]
      exact (mem_gpLevel_iff_const p k _).mp (h (projPrefix m ω₂)).2 _ _ hk⟩, by
      rw [mem_gpLevel_iff_const]
      intro ω₁ ω₂ h12
      obtain ⟨hm, hk⟩ := projPrefix_add_split_eq h12
      change ((h (projPrefix m ω₁)).1 : CantorSpace → ZMod p) (fun j ↦ ω₁ (m + j)) =
        ((h (projPrefix m ω₂)).1 : CantorSpace → ZMod p) (fun j ↦ ω₂ (m + j))
      rw [hm]
      exact (mem_gpLevel_iff_const p k _).mp (h (projPrefix m ω₂)).2 _ _ hk⟩
  left_inv g := by
    apply Subtype.ext; ext ω
    change ((restrictCyl (projPrefix m ω) g.1) : CantorSpace → ZMod p) (fun j ↦ ω (m + j)) =
      (g.1 : CantorSpace → ZMod p) ω
    rw [restrictCyl_apply, concatPrefix_projPrefix_drop]
  right_inv h := by
    funext τ; apply Subtype.ext; apply Subtype.ext; funext ω
    change ((h (projPrefix m (concatPrefix τ ω))).1 : CantorSpace → ZMod p)
      (fun j ↦ concatPrefix τ ω (m + j)) = ((h τ).1 : CantorSpace → ZMod p) ω
    simp

@[simp, grind =]
lemma gpLevelSplitEquiv_apply (p m k : ℕ) (g : gpLevel p (m + k)) (τ : CantorPrefix m) :
    (gpLevelSplitEquiv p m k g τ).1 = restrictCyl τ g.1 := rfl

@[simp, grind =]
lemma gpLevelSplitEquiv_symm_apply_coe (p m k : ℕ) (h : CantorPrefix m → gpLevel p k)
    (ω : CantorSpace) :
    (((gpLevelSplitEquiv p m k).symm h : gpLevel p (m + k)).1 : CantorSpace → ZMod p) ω =
      ((h (projPrefix m ω)).1 : CantorSpace → ZMod p) (fun j ↦ ω (m + j)) := rfl

@[simp]
lemma restrictCyl_gpLevelSplitEquiv_symm (p m k : ℕ) (h : CantorPrefix m → gpLevel p k)
    (τ : CantorPrefix m) :
    restrictCyl τ ((gpLevelSplitEquiv p m k).symm h).1 = (h τ).1 :=
  congrArg Subtype.val (congrFun ((gpLevelSplitEquiv p m k).apply_symm_apply h) τ)

lemma gpLevelFinEquiv_restrictCyl {p m k : ℕ} {g : Gp p} (hg : g ∈ gpLevel p (m + k))
    (τ : CantorPrefix m) (σ : CantorPrefix k) :
    gpLevelFinEquiv p k ⟨restrictCyl τ g, restrictCyl_mem_gpLevel_add τ hg⟩ σ =
      gpLevelFinEquiv p (m + k) ⟨g, hg⟩ (concatFin τ σ) := by
  rw [gpLevelFinEquiv_apply, gpLevelFinEquiv_apply, restrictCyl_apply, concatPrefix_concatFin]

/-! ### Hamming balls $U(n, k)$ and $V(n, k)$ -/

/-- The Hamming ball $U(n, k)$ of scale `n` and radius `k` around `0` in $G_p^{(n)}$. -/
def hammingBall (p n k : ℕ) : Set (Gp p) :=
  {g : Gp p | g ∈ gpLevel p n ∧ cylContent n {ω | (g : CantorSpace → ZMod p) ω ≠ 0} ≤ k}

lemma hammingBall_def (p n k : ℕ) :
    hammingBall p n k =
      {g : Gp p | g ∈ gpLevel p n ∧ cylContent n {ω | (g : CantorSpace → ZMod p) ω ≠ 0} ≤ k} :=
  rfl

@[simp, grind =]
lemma mem_hammingBall_iff (p n k : ℕ) (g : Gp p) :
    g ∈ hammingBall p n k ↔
      g ∈ gpLevel p n ∧ cylContent n {ω | (g : CantorSpace → ZMod p) ω ≠ 0} ≤ k := Iff.rfl

lemma hammingBall_mono_radius {p n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    hammingBall p n k₁ ⊆ hammingBall p n k₂ := fun _ ⟨hg, hcnt⟩ ↦ ⟨hg, hcnt.trans hk⟩

lemma zero_mem_hammingBall (p n k : ℕ) : (0 : Gp p) ∈ hammingBall p n k := by
  refine ⟨(gpLevel p n).zero_mem, ?_⟩; simp

lemma cylIndicator_mem_hammingBall_one (p : ℕ) {n : ℕ} (τ : CantorPrefix n) :
    cylIndicator p τ ∈ hammingBall p n 1 := by
  refine ⟨cylIndicator_mem_gpLevel p τ, ?_⟩
  have hsub : {ω : CantorSpace | (cylIndicator p τ : CantorSpace → ZMod p) ω ≠ 0} ⊆
      cylinder τ := by
    intro ω hω; by_contra hnot; exact hω (cylIndicator_apply_of_notMem hnot)
  exact (cylContent_mono hsub).trans_eq (cylContent_cylinder_self τ)

/-- The shifted Hamming ball $V(n, k) = U(n, k) + \mathbf{1}$. -/
def shiftedHammingBall (p n k : ℕ) : Set (Gp p) := (· + constOne p) '' hammingBall p n k

lemma shiftedHammingBall_def (p n k : ℕ) :
    shiftedHammingBall p n k = (· + constOne p) '' hammingBall p n k := rfl

/-- Characterization of $V(n, k) = \{g \in G_p^{(n)} : |\{\omega : g(\omega) \neq 1\}|_n \le k\}$.
-/
theorem shiftedHammingBall_eq (p n k : ℕ) :
    shiftedHammingBall p n k =
      {g : Gp p | g ∈ gpLevel p n ∧ cylContent n {ω | (g : CantorSpace → ZMod p) ω ≠ 1} ≤ k} := by
  ext g
  constructor
  · rintro ⟨u, ⟨hu, hcnt⟩, rfl⟩
    refine ⟨(gpLevel p n).add_mem hu (constOne_mem_gpLevel p n), ?_⟩
    have hset : {ω | ((u + constOne p : Gp p) : CantorSpace → ZMod p) ω ≠ 1} =
        {ω | (u : CantorSpace → ZMod p) ω ≠ 0} := by ext ω; simp [add_eq_right]
    rwa [hset]
  · rintro ⟨hg, hcnt⟩
    refine ⟨g - constOne p, ⟨(gpLevel p n).sub_mem hg (constOne_mem_gpLevel p n), ?_⟩,
      sub_add_cancel g (constOne p)⟩
    have hset : {ω | ((g - constOne p : Gp p) : CantorSpace → ZMod p) ω ≠ 0} =
        {ω | (g : CantorSpace → ZMod p) ω ≠ 1} := by ext ω; simp [sub_ne_zero]
    rwa [hset]

@[simp, grind =]
lemma mem_shiftedHammingBall_iff (p n k : ℕ) (g : Gp p) :
    g ∈ shiftedHammingBall p n k ↔
      g ∈ gpLevel p n ∧ cylContent n {ω | (g : CantorSpace → ZMod p) ω ≠ 1} ≤ k := by
  rw [shiftedHammingBall_eq]; rfl

lemma shiftedHammingBall_mono_radius {p n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    shiftedHammingBall p n k₁ ⊆ shiftedHammingBall p n k₂ := by
  intro g hg; rw [mem_shiftedHammingBall_iff] at hg ⊢; exact ⟨hg.1, hg.2.trans hk⟩

lemma constOne_mem_shiftedHammingBall (p n k : ℕ) : constOne p ∈ shiftedHammingBall p n k :=
  ⟨0, zero_mem_hammingBall p n k, zero_add _⟩

/-- The unit-radius Hamming ball $U(n, 1)$ generates $G_p^{(n)}$ as an additive subgroup. -/
theorem closure_hammingBall_one_eq (p n : ℕ) :
    AddSubgroup.closure (hammingBall p n 1) = (gpLevel p n).toAddSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]; exact fun g hg ↦ hg.1
  · intro g hg
    rw [eq_sum_cylIndicator_of_mem_gpLevel hg]
    refine AddSubgroup.sum_mem _ fun τ _ ↦ ?_
    exact ZMod.smul_mem (AddSubgroup.subset_closure (cylIndicator_mem_hammingBall_one p τ)) _

/-- Scalar multiples of elements of $U(n, k)$ remain in $U(n, k)$. -/
theorem smul_mem_hammingBall {p n k : ℕ} (c : ZMod p) {u : Gp p} (hu : u ∈ hammingBall p n k) :
    c • u ∈ hammingBall p n k := by
  refine ⟨(gpLevel p n).smul_mem c hu.1, ?_⟩
  have hsub : {ω : CantorSpace | ((c • u : Gp p) : CantorSpace → ZMod p) ω ≠ 0} ⊆
      {ω : CantorSpace | (u : CantorSpace → ZMod p) ω ≠ 0} := fun ω hcu hu0 ↦ by
    apply hcu; simp [hu0]
  exact (cylContent_mono hsub).trans hu.2

/-- The unit-radius Hamming ball $U(n, 1)$ is invariant under scalar multiplication. -/
theorem smul_mem_hammingBall_one {p n : ℕ} (c : ZMod p) {u : Gp p} (hu : u ∈ hammingBall p n 1) :
    c • u ∈ hammingBall p n 1 := smul_mem_hammingBall c hu

/-- Triangle inequality for Hamming balls: `U(n, k₁) + U(n, k₂) ⊆ U(n, k₁ + k₂)`. -/
theorem add_mem_hammingBall {p n k₁ k₂ : ℕ} {u v : Gp p}
    (hu : u ∈ hammingBall p n k₁) (hv : v ∈ hammingBall p n k₂) :
    u + v ∈ hammingBall p n (k₁ + k₂) := by
  classical
  have huv : u + v ∈ gpLevel p n := (gpLevel p n).add_mem hu.1 hv.1
  refine ⟨huv, ?_⟩
  rw [cylContent_preimage_ne_eq huv 0]
  have hsub :
      Finset.univ.filter
          (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨u + v, huv⟩ τ ≠ 0) ⊆
        Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨u, hu.1⟩ τ ≠ 0) ∪
          Finset.univ.filter (fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨v, hv.1⟩ τ ≠ 0) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hτ ⊢
    by_contra hboth
    push Not at hboth
    apply hτ
    have hadd : gpLevelFinEquiv p n ⟨u + v, huv⟩ =
        gpLevelFinEquiv p n ⟨u, hu.1⟩ + gpLevelFinEquiv p n ⟨v, hv.1⟩ :=
      (gpLevelFinEquiv p n).map_add ⟨u, hu.1⟩ ⟨v, hv.1⟩
    rw [hadd, Pi.add_apply, hboth.1, hboth.2, add_zero]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [← cylContent_preimage_ne_eq hu.1 0, ← cylContent_preimage_ne_eq hv.1 0] at hc
  exact hc.trans (Nat.add_le_add hu.2 hv.2)

/-- Any list sum of at most `d` elements of $U(n, 1)$ lies in $U(n, d)$. -/
theorem list_sum_mem_hammingBall {p n d : ℕ} (l : List (Gp p))
    (hl : ∀ u ∈ l, u ∈ hammingBall p n 1) (hlen : l.length ≤ d) :
    l.sum ∈ hammingBall p n d := by
  have hlen_sum : ∀ l : List (Gp p), (∀ u ∈ l, u ∈ hammingBall p n 1) →
      l.sum ∈ hammingBall p n l.length := by
    intro l hl'
    induction l with
    | nil => exact zero_mem_hammingBall p n 0
    | cons u us ih =>
      have hu : u ∈ hammingBall p n 1 := hl' u List.mem_cons_self
      have hus : ∀ v ∈ us, v ∈ hammingBall p n 1 :=
        fun v hv ↦ hl' v (List.mem_cons_of_mem u hv)
      simpa [List.sum_cons, Nat.add_comm 1 us.length] using add_mem_hammingBall hu (ih hus)
  exact hammingBall_mono_radius hlen (hlen_sum l hl)

/-- The Hamming ball $U(n, d)$ contains all finite sums of at most `d` elements of $U(n, 1)$. -/
theorem sum_mem_hammingBall {ι : Type*} {p n d : ℕ} (s : Finset ι) (f : ι → Gp p)
    (hs : ∀ i ∈ s, f i ∈ hammingBall p n 1) (hd : s.card ≤ d) :
    ∑ i ∈ s, f i ∈ hammingBall p n d := by
  classical
  have hcard_sum : ∀ s : Finset ι, (∀ i ∈ s, f i ∈ hammingBall p n 1) →
      ∑ i ∈ s, f i ∈ hammingBall p n s.card := by
    intro s hs'
    induction s using Finset.induction_on with
    | empty => exact zero_mem_hammingBall p n 0
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have ha_mem : f a ∈ hammingBall p n 1 := hs' a (Finset.mem_insert_self a t)
      have ht_mem : ∀ i ∈ t, f i ∈ hammingBall p n 1 :=
        fun i hi ↦ hs' i (Finset.mem_insert_of_mem hi)
      simpa [Nat.add_comm 1 t.card] using add_mem_hammingBall ha_mem (ih ht_mem)
  exact hammingBall_mono_radius hd (hcard_sum s hs)

/-- Restriction to a length-`m` cylinder preserves Hamming balls while reducing scale by `m`. -/
theorem restrictCyl_mem_hammingBall {p m n k : ℕ} (τ : CantorPrefix m) {u : Gp p}
    (hu : u ∈ hammingBall p n k) (hmn : m ≤ n) :
    restrictCyl τ u ∈ hammingBall p (n - m) k := by
  classical
  have hres_lvl : restrictCyl τ u ∈ gpLevel p (n - m) := restrictCyl_mem_gpLevel τ hu.1
  refine ⟨hres_lvl, ?_⟩
  rw [cylContent_preimage_ne_eq hres_lvl 0]
  have hadd : m + (n - m) = n := Nat.add_sub_cancel' hmn
  let emb : CantorPrefix (n - m) → CantorPrefix n :=
    fun σ ↦ (concatFin τ σ) ∘ Fin.cast hadd.symm
  have hemb_inj : Function.Injective emb := by
    intro σ₁ σ₂ h12
    have hcat : concatPrefixEquiv m (n - m) (τ, σ₁) = concatPrefixEquiv m (n - m) (τ, σ₂) :=
      funext fun i ↦ by simpa [emb] using congrFun h12 (Fin.cast hadd i)
    exact congrArg Prod.snd ((concatPrefixEquiv m (n - m)).injective hcat)
  have hmaps :
      ∀ σ ∈ Finset.univ.filter
          (fun σ : CantorPrefix (n - m) ↦
            gpLevelFinEquiv p (n - m) ⟨restrictCyl τ u, hres_lvl⟩ σ ≠ 0),
        emb σ ∈ Finset.univ.filter
          (fun ρ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨u, hu.1⟩ ρ ≠ 0) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hproj : projPrefix n (concatPrefix (concatFin τ σ) (fun _ ↦ 0)) = emb σ := by
      funext i
      simp only [emb, Function.comp_apply, projPrefix_apply]
      have hi : i.1 < m + (n - m) := by rw [hadd]; exact i.isLt
      rw [concatPrefix_lt _ _ hi]; rfl
    have heval : gpLevelFinEquiv p n ⟨u, hu.1⟩ (emb σ) =
        gpLevelFinEquiv p (n - m) ⟨restrictCyl τ u, hres_lvl⟩ σ := by
      calc
        gpLevelFinEquiv p n ⟨u, hu.1⟩ (emb σ)
            = (u : CantorSpace → ZMod p) (concatPrefix (concatFin τ σ) (fun _ ↦ 0)) :=
          (gpLevelFinEquiv_apply_of_mem_cylinder hu.1 (mem_cylinder_iff _ _ |>.mpr hproj)).symm
        _ = (u : CantorSpace → ZMod p) (concatPrefix τ (concatPrefix σ (fun _ ↦ 0))) := by
          rw [concatPrefix_concatFin]
        _ = gpLevelFinEquiv p (n - m) ⟨restrictCyl τ u, hres_lvl⟩ σ := by
          rw [gpLevelFinEquiv_apply]; rfl
    rwa [heval]
  have hcard := Finset.card_le_card_of_injOn emb hmaps (fun _ _ _ _ h ↦ hemb_inj h)
  rw [← cylContent_preimage_ne_eq hu.1 0] at hcard
  exact hcard.trans hu.2

/-- Additive-scale variant of `restrictCyl_mem_hammingBall`. -/
theorem restrictCyl_mem_hammingBall_add {p m k r : ℕ} (τ : CantorPrefix m) {u : Gp p}
    (hu : u ∈ hammingBall p (m + k) r) :
    restrictCyl τ u ∈ hammingBall p k r := by
  simpa [Nat.add_sub_cancel_left] using restrictCyl_mem_hammingBall τ hu (Nat.le_add_right m k)

/-- Lemma 3.2 (i) for shifted Hamming balls: if $m \le n$ and $v \in V(n, k)$, then
$v_\tau \in V(n - m, k)$ for every $\tau \in \Omega_m$. -/
theorem restrictCyl_mem_shiftedHammingBall {p m n k : ℕ} (τ : CantorPrefix m) {v : Gp p}
    (hv : v ∈ shiftedHammingBall p n k) (hmn : m ≤ n) :
    restrictCyl τ v ∈ shiftedHammingBall p (n - m) k := by
  rcases hv with ⟨u, hu, rfl⟩
  exact ⟨restrictCyl τ u, restrictCyl_mem_hammingBall τ hu hmn, by simp⟩

/-- Lemma 3.2 (ii): for all $v \in V(n, k)$ and $r, k' \in \mathbb{N}$, at least
$|\Omega_n| - k = 2^n - k$ dyadic intervals $\tau \in \Omega_n$ satisfy
$v_\tau = \mathbf{1} \in V(r, k')$. -/
theorem card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall {p n k r k' : ℕ} {v : Gp p}
    (hv : v ∈ shiftedHammingBall p n k) :
    2 ^ n - k ≤
      Nat.card {τ : CantorPrefix n //
        restrictCyl τ v = constOne p ∧ restrictCyl τ v ∈ shiftedHammingBall p r k'} := by
  classical
  rw [mem_shiftedHammingBall_iff] at hv
  have hcompl := cylContent_preimage_compl hv.1 ({1} : Set (ZMod p))
  have hge : 2 ^ n - k ≤ cylContent n ((v : CantorSpace → ZMod p) ⁻¹' {1}) := by
    have hne : (v : CantorSpace → ZMod p) ⁻¹' ({1} : Set (ZMod p))ᶜ =
        {ω : CantorSpace | (v : CantorSpace → ZMod p) ω ≠ 1} := rfl
    rw [hne] at hcompl
    omega
  rw [cylContent_preimage_singleton_eq hv.1 1] at hge
  have heq :
      Nat.card {τ : CantorPrefix n //
          restrictCyl τ v = constOne p ∧ restrictCyl τ v ∈ shiftedHammingBall p r k'} =
        (Finset.univ.filter fun τ : CantorPrefix n ↦ gpLevelFinEquiv p n ⟨v, hv.1⟩ τ = 1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 : constFn p (gpLevelFinEquiv p n ⟨v, hv.1⟩ τ) = constFn p 1 := by
        simpa [constOne_def] using (restrictCyl_gpLevel_eq_constFn τ hv.1).symm.trans h.1
      simpa using congrFun (congrArg (fun g : Gp p ↦ (g : CantorSpace → ZMod p)) h1) (fun _ ↦ 0)
    · intro h
      have hres : restrictCyl τ v = constOne p := by
        rw [restrictCyl_gpLevel_eq_constFn τ hv.1, h, constOne_def]
      exact ⟨hres, hres.symm ▸ constOne_mem_shiftedHammingBall p r k'⟩
  exact heq ▸ hge

/-- Note that $n - k \le 2^n - k$, so Lemma 3.2 (ii) also gives at least $n - k$ intervals. -/
theorem card_restrictCyl_eq_constOne_ge_sub {p n k r k' : ℕ} {v : Gp p}
    (hv : v ∈ shiftedHammingBall p n k) :
    n - k ≤
      Nat.card {τ : CantorPrefix n //
        restrictCyl τ v = constOne p ∧ restrictCyl τ v ∈ shiftedHammingBall p r k'} :=
  (Nat.sub_le_sub_right (Nat.le_of_lt Nat.lt_two_pow_self) k).trans
    (card_restrictCyl_eq_constOne_of_mem_shiftedHammingBall hv)

/-! ### Non-vacuity sanity checks on `p = 2` and `p = 3` -/

/-- Sanity check: $\mathbf{1} \in V(1, 0)$ in $G_2$. -/
theorem constOne_mem_shiftedHammingBall_two : constOne 2 ∈ shiftedHammingBall 2 1 0 :=
  constOne_mem_shiftedHammingBall 2 1 0

/-- Sanity check: $\mathbf{1} \in V(2, 0)$ in $G_3$. -/
theorem constOne_mem_shiftedHammingBall_three : constOne 3 ∈ shiftedHammingBall 3 2 0 :=
  constOne_mem_shiftedHammingBall 3 2 0

/-- Sanity check: $|[0]|_1 = 1$. -/
theorem cylContent_one_zero_cyl : cylContent 1 (cylinder (fun _ : Fin 1 ↦ 0)) = 1 :=
  cylContent_cylinder_self (fun _ : Fin 1 ↦ 0)

/-- Positive and negative Hamming-ball sanity checks on `p = 2`: the indicator `1_{[0]}` belongs
to `U(1, 1)` and not to `U(1, 0)`. -/
theorem cylIndicator_mem_and_notMem_hammingBall_two :
    cylIndicator 2 (fun _ : Fin 1 ↦ 0) ∈ hammingBall 2 1 1 ∧
      cylIndicator 2 (fun _ : Fin 1 ↦ 0) ∉ hammingBall 2 1 0 := by
  refine ⟨cylIndicator_mem_hammingBall_one 2 (fun _ : Fin 1 ↦ 0), ?_⟩
  intro h0
  rw [mem_hammingBall_iff] at h0
  have hsub : cylinder (fun _ : Fin 1 ↦ (0 : Fin 2)) ⊆
      {ω : CantorSpace | (cylIndicator 2 (fun _ : Fin 1 ↦ 0) : CantorSpace → ZMod 2) ω ≠ 0} := by
    intro ω hω
    change (cylIndicator 2 (fun _ : Fin 1 ↦ 0) : CantorSpace → ZMod 2) ω ≠ 0
    rw [cylIndicator_apply_of_mem hω]
    decide
  have h1 : 1 ≤ cylContent 1
      {ω | (cylIndicator 2 (fun _ : Fin 1 ↦ 0) : CantorSpace → ZMod 2) ω ≠ 0} := by
    simpa [cylContent_one_zero_cyl] using cylContent_mono (n := 1) hsub
  omega

/-- Sanity check: $G_2$ is nontrivial. -/
theorem nontrivial_gp_two : Nontrivial (Gp 2) := inferInstance

/-- Sanity check: $G_3^{\oplus}$ is nontrivial. -/
theorem nontrivial_gpDirectSum_three : Nontrivial (GpDirectSum 3) := by
  refine ⟨⟨DirectSum.of (fun _ ↦ ZMod 3) 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h 0
  rw [DirectSum.of_eq_same, DirectSum.zero_apply] at h0
  exact one_ne_zero h0

end Papers.arxiv_1608_01014
