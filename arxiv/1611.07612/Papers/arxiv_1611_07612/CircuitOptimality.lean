module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Muła, Nathan Kurz, Daniel Lemire,
   "Faster Population Counts Using AVX2 Instructions", arXiv:1611.07612,
   https://arxiv.org/abs/1611.07612, DOI: https://doi.org/10.1093/comjnl/bxx046. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Signature
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
import Mathlib.Tactic.FinCases

/-!
# Single-Bit Carry-Save Adder and Circuit Optimality (`arXiv:1611.07612`, §2, Table 1 & Fig. 6)

Formalization of the single-bit carry-save adder (full adder) specification (`Table 1`,
`main.tex:382-437`) and the circuit size and dependency-depth optimality claims at
`main.tex:384-389` (citing Knuth, *The Art of Computer Programming*, Vol. 4A, §7.1.2):

- Exact equivalence between `(a ∧ b) ∨ ((a ⊕ b) ∧ c)` and `Cslib.Circuits.Boolean.maj3`,
  giving `2 * h + l = a + b + c` across all 8 input combinations (`Table 1`).
- Explicit 5-gate (2 XOR, 2 AND, 1 OR), depth-3 straight-line Boolean circuit `csaCircuit`
  over the canonical full binary basis `Cslib.Circuits.fullSignature 2 Bool`.
- Unconditional lower bounds proving that every circuit over `fullSignature 2 Bool`
  (all 16 two-input Boolean operations and constants) computing the 1-bit CSA requires
  at least `5` gates (`csa_circuit_size_ge_five`) and depth at least `3`
  (`csa_circuit_depth_ge_three`).

## Main definitions

- `Papers.arxiv_1611_07612.csaBitHigh`, `Papers.arxiv_1611_07612.csaBitLow`:
  carry and sum bits of the 1-bit carry-save adder.
- `Papers.arxiv_1611_07612.csaBitFn`: 3-input, 2-output Boolean specification of 1-bit CSA.
- `Papers.arxiv_1611_07612.csaCircuit`: explicit 5-gate, depth-3 circuit over
  `Cslib.Circuits.fullSignature 2 Bool`.

## Main results

- `Papers.arxiv_1611_07612.csaBitHigh_eq_maj3`
- `Papers.arxiv_1611_07612.csaBit_spec` (`Table 1`)
- `Papers.arxiv_1611_07612.csaCircuit_size`, `Papers.arxiv_1611_07612.csaCircuit_depth`,
  `Papers.arxiv_1611_07612.csaCircuit_computes`
- `Papers.arxiv_1611_07612.csa_circuit_size_ge_five`
- `Papers.arxiv_1611_07612.csa_circuit_depth_ge_three`
-/

public section

namespace Papers.arxiv_1611_07612

open Cslib.Circuits

/-! ### 1. Single-Bit Carry-Save Adder (`Table 1`, `main.tex:382-437`) -/

/-- Most significant (carry) bit of the single-bit carry-save adder (`main.tex:382`, `Table 1`):
`(a ∧ b) ∨ ((a ⊕ b) ∧ c)`. -/
def csaBitHigh (a b c : Bool) : Bool :=
  (a && b) || ((a ^^ b) && c)

/-- Least significant (sum) bit of the single-bit carry-save adder (`main.tex:382`, `Table 1`):
`(a ⊕ b) ⊕ c`. -/
def csaBitLow (a b c : Bool) : Bool :=
  (a ^^ b) ^^ c

/-- The CSA carry expression equals `Cslib.Circuits.Boolean.maj3`. -/
theorem csaBitHigh_eq_maj3 (a b c : Bool) :
    csaBitHigh a b c = Cslib.Circuits.Boolean.maj3 a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Single-bit CSA specification (`Table 1`, `main.tex:382-422`):
`2 * h + l = a + b + c`. -/
theorem csaBit_spec (a b c : Bool) :
    2 * (csaBitHigh a b c).toNat + (csaBitLow a b c).toNat =
      a.toNat + b.toNat + c.toNat := by
  rw [csaBitHigh_eq_maj3]
  unfold csaBitLow
  have h := Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3 a b c
  omega

/-- Exhaustive 8-row verification of `Table 1` (`main.tex:414-421`). -/
theorem table1_verification :
    ∀ a b c : Bool,
      2 * (csaBitHigh a b c).toNat + (csaBitLow a b c).toNat =
        a.toNat + b.toNat + c.toNat :=
  csaBit_spec

/-! ### 2. Explicit 5-Gate, Depth-3 CSA Circuit (`main.tex:384-389`) -/

/-- The 3-input, 2-output Boolean function computed by a 1-bit carry-save adder:
output `0` is `csaBitLow` (`a ⊕ b ⊕ c`), output `1` is `csaBitHigh` (`maj3 a b c`). -/
def csaBitFn (x : Fin 3 → Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => csaBitLow (x 0) (x 1) (x 2)
  | ⟨1, _⟩ => csaBitHigh (x 0) (x 1) (x 2)

private abbrev fullBinSig : Signature := fullSignature 2 Bool

private def xorOp : FullOp 2 Bool := .fn fun t ↦ t 0 ^^ t 1
private def andOp : FullOp 2 Bool := .fn fun t ↦ t 0 && t 1
private def orOp : FullOp 2 Bool := .fn fun t ↦ t 0 || t 1

/-- Explicit 5-gate, depth-3 straight-line Boolean circuit implementing `Fig. 6`'s CSA
(2 XOR, 2 AND, 1 OR) over `Cslib.Circuits.fullSignature 2 Bool` (`main.tex:384-389`):
- Gate 0: `u = a ⊕ b` (depth 1)
- Gate 1: `a ∧ b` (depth 1)
- Gate 2: `u ∧ c` (depth 2)
- Gate 3: `h = (a ∧ b) ∨ (u ∧ c)` (depth 3)
- Gate 4: `l = u ⊕ c` (depth 2) -/
def csaCircuit : Circuit (fullSignature 2 Bool) 3 2 where
  size := 5
  program :=
    let p0 : Program fullBinSig 3 0 := .empty
    let p1 := p0.gate ⟨xorOp, ![.input 0, .input 1]⟩
    let p2 := p1.gate ⟨andOp, ![.input 0, .input 1]⟩
    let p3 := p2.gate ⟨andOp, ![.gate 0, .input 2]⟩
    let p4 := p3.gate ⟨orOp, ![.gate 1, .gate 2]⟩
    p4.gate ⟨xorOp, ![.gate 0, .input 2]⟩
  outputs := ![.gate 4, .gate 3]

/-- `csaCircuit` uses exactly 5 binary gates (`main.tex:389`). -/
theorem csaCircuit_size : csaCircuit.size = 5 := by
  unfold csaCircuit
  rfl

/-- `csaCircuit` has dependency depth 3 (`main.tex:389`). -/
theorem csaCircuit_depth : csaCircuit.depth = 3 := by
  unfold csaCircuit
  decide

/-- `csaCircuit` computes `csaBitFn` under `Cslib.Circuits.fullInterpretation`. -/
theorem csaCircuit_computes : csaCircuit.Computes fullInterpretation csaBitFn := by
  intro x
  funext j
  fin_cases j <;> rfl

/-! ### 3. 5-Gate & Depth-3 Optimality Over All Binary Boolean Gates (`main.tex:389`) -/

private def maj3Fn (x : Fin 3 → Bool) : Bool :=
  Cslib.Circuits.Boolean.maj3 (x 0) (x 1) (x 2)

private def parity3Fn (x : Fin 3 → Bool) : Bool :=
  (x 0 ^^ x 1) ^^ x 2

private def eq3Fn (x : Fin 3 → Bool) : Bool :=
  (x 0 == x 1) && (x 1 == x 2)

/-- A 3-variable Boolean function `g` is obtained by applying a single binary operation (or
constant) from `fullSignature 2 Bool` to wires `u, v`. -/
private def IsBinComb (u v g : (Fin 3 → Bool) → Bool) : Prop :=
  ∃ f : Bool → Bool → Bool, ∀ x, g x = f (u x) (v x)

private theorem isBinComb_symm {u v g : (Fin 3 → Bool) → Bool}
    (h : IsBinComb u v g) : IsBinComb v u g := by
  rcases h with ⟨f, hf⟩
  exact ⟨fun a b ↦ f b a, fun x ↦ hf x⟩

private theorem isBinComb_not {u v g : (Fin 3 → Bool) → Bool}
    (h : IsBinComb u v g) : IsBinComb u v (fun x ↦ !g x) := by
  rcases h with ⟨f, hf⟩
  exact ⟨fun a b ↦ !(f a b), fun x ↦ by dsimp only; rw [hf]⟩

private theorem gateFunction_gate_last_fn {g : ℕ} (p : Program (fullSignature 2 Bool) 3 g)
    (op : (Fin 2 → Bool) → Bool)
    (wires : Fin ((fullSignature 2 Bool).Arity (FullOp.fn op)) → Wire 3 g) (x : Fin 3 → Bool) :
    (p.gate ⟨.fn op, wires⟩).gateFunction fullInterpretation (Fin.last g) x =
      op (fun i ↦ p.wireFunction fullInterpretation (wires i) x) := by
  rw [Program.gateFunction_gate_last]
  rfl

private theorem circuit_eval_eq_wireFunction (c : Circuit (fullSignature 2 Bool) 3 2)
    (x : Fin 3 → Bool) (k : Fin 2) :
    c.eval fullInterpretation x k = c.program.wireFunction fullInterpretation (c.outputs k) x :=
  rfl

private theorem line_eval_isBinComb {g : ℕ} (p : Program (fullSignature 2 Bool) 3 g)
    (line : Line (fullSignature 2 Bool) 3 g) :
    ∃ w₁ w₂ : Wire 3 g,
      IsBinComb (p.wireFunction fullInterpretation w₁)
        (p.wireFunction fullInterpretation w₂)
        ((p.gate line).gateFunction fullInterpretation (Fin.last g)) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | fn op =>
    refine ⟨wires ⟨0, Nat.zero_lt_two⟩, wires ⟨1, Nat.one_lt_two⟩, fun a b ↦ op ![a, b], fun x ↦ ?_⟩
    exact (gateFunction_gate_last_fn p op wires x).trans
      (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))
  | con c =>
    refine ⟨.input 0, .input 0, fun _ _ ↦ c, fun x ↦ ?_⟩
    rw [Program.gateFunction_gate_last]
    rfl

private theorem at_most_two_slices_of_isBinComb {u v g : (Fin 3 → Bool) → Bool}
    (h : IsBinComb u v g) (i : Fin 3)
    (hu : ∀ x b, u (Function.update x i b) = u x)
    (hv : ∀ x y b, v (Function.update x i b) = v (Function.update y i b))
    (x₁ x₂ x₃ : Fin 3 → Bool) :
    (∀ b, g (Function.update x₁ i b) = g (Function.update x₂ i b)) ∨
    (∀ b, g (Function.update x₁ i b) = g (Function.update x₃ i b)) ∨
    (∀ b, g (Function.update x₂ i b) = g (Function.update x₃ i b)) := by
  rcases h with ⟨f, hf⟩
  cases h1 : u x₁ <;> cases h2 : u x₂ <;> cases h3 : u x₃
  · exact Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h2, hv x₁ x₂ b]
  · exact Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h2, hv x₁ x₂ b]
  · exact Or.inr (Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h3, hv x₁ x₃ b])
  · exact Or.inr (Or.inr fun b ↦ by rw [hf, hf, hu, hu, h2, h3, hv x₂ x₃ b])
  · exact Or.inr (Or.inr fun b ↦ by rw [hf, hf, hu, hu, h2, h3, hv x₂ x₃ b])
  · exact Or.inr (Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h3, hv x₁ x₃ b])
  · exact Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h2, hv x₁ x₂ b]
  · exact Or.inl fun b ↦ by rw [hf, hf, hu, hu, h1, h2, hv x₁ x₂ b]

private theorem exists_unused_coord_of_input_pair (i j : Fin 3) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem indep_of_isBinComb_inputs {u v g : (Fin 3 → Bool) → Bool}
    (h : IsBinComb u v g) {k : Fin 3}
    (hu : ∀ x b, u (Function.update x k b) = u x)
    (hv : ∀ x b, v (Function.update x k b) = v x) :
    ∀ x b, g (Function.update x k b) = g x := by
  rcases h with ⟨f, hf⟩
  intro x b
  rw [hf, hf, hu, hv]

private theorem maj3_three_slices (i : Fin 3) :
    ∃ x₁ x₂ x₃ : Fin 3 → Bool,
      (∃ b, maj3Fn (Function.update x₁ i b) ≠ maj3Fn (Function.update x₂ i b)) ∧
      (∃ b, maj3Fn (Function.update x₁ i b) ≠ maj3Fn (Function.update x₃ i b)) ∧
      (∃ b, maj3Fn (Function.update x₂ i b) ≠ maj3Fn (Function.update x₃ i b)) := by
  fin_cases i
  · exact ⟨![false, false, false], ![false, false, true], ![false, true, true],
      ⟨true, by decide⟩, ⟨false, by decide⟩, ⟨false, by decide⟩⟩
  · exact ⟨![false, false, false], ![false, false, true], ![true, false, true],
      ⟨true, by decide⟩, ⟨false, by decide⟩, ⟨false, by decide⟩⟩
  · exact ⟨![false, false, false], ![false, true, false], ![true, true, false],
      ⟨true, by decide⟩, ⟨false, by decide⟩, ⟨false, by decide⟩⟩

private theorem eq3_three_slices (i : Fin 3) :
    ∃ x₁ x₂ x₃ : Fin 3 → Bool,
      (∃ b, eq3Fn (Function.update x₁ i b) ≠ eq3Fn (Function.update x₂ i b)) ∧
      (∃ b, eq3Fn (Function.update x₁ i b) ≠ eq3Fn (Function.update x₃ i b)) ∧
      (∃ b, eq3Fn (Function.update x₂ i b) ≠ eq3Fn (Function.update x₃ i b)) := by
  fin_cases i
  · exact ⟨![false, false, false], ![false, false, true], ![false, true, true],
      ⟨false, by decide⟩, ⟨false, by decide⟩, ⟨true, by decide⟩⟩
  · exact ⟨![false, false, false], ![false, false, true], ![true, false, true],
      ⟨false, by decide⟩, ⟨false, by decide⟩, ⟨true, by decide⟩⟩
  · exact ⟨![false, false, false], ![false, true, false], ![true, true, false],
      ⟨false, by decide⟩, ⟨false, by decide⟩, ⟨true, by decide⟩⟩

private theorem maj3_depends_all (k : Fin 3) :
    ∃ x b, maj3Fn (Function.update x k b) ≠ maj3Fn x := by
  fin_cases k
  · exact ⟨![false, false, true], true, by decide⟩
  · exact ⟨![false, false, true], true, by decide⟩
  · exact ⟨![false, true, false], true, by decide⟩

private theorem eq3_depends_all (k : Fin 3) :
    ∃ x b, eq3Fn (Function.update x k b) ≠ eq3Fn x := by
  fin_cases k
  · exact ⟨![false, false, false], true, by decide⟩
  · exact ⟨![false, false, false], true, by decide⟩
  · exact ⟨![false, false, false], true, by decide⟩

private theorem parity3_depends_all (k : Fin 3) :
    ∃ x b, parity3Fn (Function.update x k b) ≠ parity3Fn x := by
  fin_cases k
  · exact ⟨![false, false, false], true, by decide⟩
  · exact ⟨![false, false, false], true, by decide⟩
  · exact ⟨![false, false, false], true, by decide⟩

private theorem not_two_gate_of_three_slices {g : (Fin 3 → Bool) → Bool}
    (hdep : ∀ k : Fin 3, ∃ x b, g (Function.update x k b) ≠ g x)
    (hslices : ∀ i : Fin 3, ∃ x₁ x₂ x₃ : Fin 3 → Bool,
      (∃ b, g (Function.update x₁ i b) ≠ g (Function.update x₂ i b)) ∧
      (∃ b, g (Function.update x₁ i b) ≠ g (Function.update x₃ i b)) ∧
      (∃ b, g (Function.update x₂ i b) ≠ g (Function.update x₃ i b)))
    {g₁ : (Fin 3 → Bool) → Bool}
    (hg₁ : ∃ k : Fin 3, ∀ x b, g₁ (Function.update x k b) = g₁ x)
    (hg : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₁ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₁ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v g) : False := by
  obtain ⟨k, hk⟩ := hg₁
  obtain ⟨u, v, hu, hv, hcomb⟩ := hg
  rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
  · obtain ⟨x, b, hne⟩ := hdep k
    exact hne (indep_of_isBinComb_inputs hcomb hk hk x b)
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ := hslices j
      rcases at_most_two_slices_of_isBinComb hcomb j hk
        (fun x y b ↦ by simp) x₁ x₂ x₃ with h | h | h
      · obtain ⟨b, hb⟩ := h12; exact hb (h b)
      · obtain ⟨b, hb⟩ := h13; exact hb (h b)
      · obtain ⟨b, hb⟩ := h23; exact hb (h b)
    · obtain ⟨x, b, hne⟩ := hdep k
      exact hne (indep_of_isBinComb_inputs hcomb hk
        (fun y c ↦ by simp [Function.update, hjk]) x b)
  · by_cases hik : i = k
    · subst hik
      obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ := hslices i
      rcases at_most_two_slices_of_isBinComb (isBinComb_symm hcomb) i hk
        (fun x y b ↦ by simp) x₁ x₂ x₃ with h | h | h
      · obtain ⟨b, hb⟩ := h12; exact hb (h b)
      · obtain ⟨b, hb⟩ := h13; exact hb (h b)
      · obtain ⟨b, hb⟩ := h23; exact hb (h b)
    · obtain ⟨x, b, hne⟩ := hdep k
      exact hne (indep_of_isBinComb_inputs hcomb
        (fun y c ↦ by simp [Function.update, hik]) hk x b)
  · obtain ⟨m, hmi, hmj⟩ := exists_unused_coord_of_input_pair i j
    obtain ⟨x, b, hne⟩ := hdep m
    exact hne (indep_of_isBinComb_inputs hcomb
      (fun y c ↦ by simp [Function.update, hmi.symm])
      (fun y c ↦ by simp [Function.update, hmj.symm]) x b)

/-- If `g x = f (u x) (v x)` is non-constant on both the `u = false` and `u = true` fibers,
then `v` is one of `g`, `!g`, `g ⊕ u`, or `!(g ⊕ u)`. -/
private theorem eq_id_not_xor_xnor_of_nonconst_fibers {u v g : (Fin 3 → Bool) → Bool}
    {f : Bool → Bool → Bool} (hf : ∀ x, g x = f (u x) (v x))
    (h0 : ∃ x y, u x = false ∧ u y = false ∧ g x ≠ g y)
    (h1 : ∃ x y, u x = true ∧ u y = true ∧ g x ≠ g y) :
    (∀ x, v x = g x) ∨ (∀ x, v x = !g x) ∨
      (∀ x, v x = (g x ^^ u x)) ∨ (∀ x, v x = !(g x ^^ u x)) := by
  have hneq0 : f false false ≠ f false true := by
    obtain ⟨x, y, hux, huy, hne⟩ := h0
    intro heq
    apply hne
    rw [hf, hf, hux, huy]
    cases v x <;> cases v y <;> simp_all
  have hneq1 : f true false ≠ f true true := by
    obtain ⟨x, y, hux, huy, hne⟩ := h1
    intro heq
    apply hne
    rw [hf, hf, hux, huy]
    cases v x <;> cases v y <;> simp_all
  cases hff : f false false <;> cases hft : f false true <;>
    cases htf : f true false <;> cases htt : f true true
  all_goals try exact absurd (hff.trans hft.symm) hneq0
  all_goals try exact absurd (htf.trans htt.symm) hneq1
  · exact Or.inl fun x ↦ by have := hf x; cases hu : u x <;> cases hv : v x <;> simp_all
  · exact Or.inr (Or.inr (Or.inl fun x ↦ by
      have := hf x; cases hu : u x <;> cases hv : v x <;> simp_all))
  · exact Or.inr (Or.inr (Or.inr fun x ↦ by
      have := hf x; cases hu : u x <;> cases hv : v x <;> simp_all))
  · exact Or.inr (Or.inl fun x ↦ by
      have := hf x; cases hu : u x <;> cases hv : v x <;> simp_all)

private theorem not_two_gate_maj3_xor_input (i : Fin 3) (neg : Bool)
    {g₁ g₂ : (Fin 3 → Bool) → Bool}
    (hg₂_eq : ∀ x, g₂ x = (neg ^^ (maj3Fn x ^^ x i)))
    (hg₁ : ∃ k : Fin 3, ∀ x b, g₁ (Function.update x k b) = g₁ x)
    (hg₂ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₁ ∨ ∃ j : Fin 3, u = fun x ↦ x j) ∧
      (v = g₁ ∨ ∃ j : Fin 3, v = fun x ↦ x j) ∧
      IsBinComb u v g₂) : False := by
  have hnonconst_not_eq_compl : ∀ m : Fin 3,
      (∃ x y, x m = false ∧ y m = false ∧ g₂ x ≠ g₂ y) ∧
      (∃ x y, x m = true ∧ y m = true ∧ g₂ x ≠ g₂ y) ∧
      (∃ x, g₂ (Function.update x m false) ≠ g₂ (Function.update x m true)) ∧
      (∃ x, g₂ (Function.update x m false) = g₂ (Function.update x m true)) := by
    intro m
    fin_cases i <;> fin_cases m <;> cases neg
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · first
        | exact ⟨![false, false, false], ![false, true, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, false], ![true, false, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, false], ![true, true, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, false], ![false, false, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, false], ![false, true, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, false], ![true, false, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
      · first
        | exact ⟨![true, true, true], ![true, false, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![true, true, true], ![false, true, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![true, true, true], ![false, false, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![true, true, true], ![true, true, false], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![true, true, true], ![true, false, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![true, true, true], ![false, true, true], rfl, rfl,
            by rw [hg₂_eq, hg₂_eq]; decide⟩
      · first
        | exact ⟨![false, false, false], by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, true], by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, true, false], by rw [hg₂_eq, hg₂_eq]; decide⟩
      · first
        | exact ⟨![false, false, false], by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, false, true], by rw [hg₂_eq, hg₂_eq]; decide⟩
        | exact ⟨![false, true, false], by rw [hg₂_eq, hg₂_eq]; decide⟩
  obtain ⟨k, hk⟩ := hg₁
  obtain ⟨u, v, hu, hv, hcomb⟩ := hg₂
  have haux : ∀ (j : Fin 3) (_hc : IsBinComb (fun x ↦ x j) g₁ g₂), False := by
    intro j hc
    by_cases hjk : j = k
    · subst hjk
      rcases hc with ⟨f, hf⟩
      dsimp only at hf
      obtain ⟨h0, h1, hdiff, hsame⟩ := hnonconst_not_eq_compl j
      have hf0 : f false false ≠ f false true := by
        obtain ⟨x, y, hxm, hym, hne⟩ := h0
        intro heq; apply hne; rw [hf, hf, hxm, hym]; cases g₁ x <;> cases g₁ y <;> simp_all
      have hf1 : f true false ≠ f true true := by
        obtain ⟨x, y, hxm, hym, hne⟩ := h1
        intro heq; apply hne; rw [hf, hf, hxm, hym]; cases g₁ x <;> cases g₁ y <;> simp_all
      have hcases : (∀ b, f false b = f true b) ∨ (∀ b, f false b = !f true b) := by
        cases h00 : f false false <;> cases h01 : f false true <;>
          cases h10 : f true false <;> cases h11 : f true true
        all_goals try exact absurd (h00.trans h01.symm) hf0
        all_goals try exact absurd (h10.trans h11.symm) hf1
        · left; intro b; cases b <;> simp_all
        · right; intro b; cases b <;> simp_all
        · right; intro b; cases b <;> simp_all
        · left; intro b; cases b <;> simp_all
      rcases hcases with heq | hneg
      · obtain ⟨x, hx⟩ := hdiff
        apply hx
        rw [hf, hf, Function.update_self, Function.update_self, hk, hk, heq]
      · obtain ⟨x, hx⟩ := hsame
        rw [hf, hf, Function.update_self, Function.update_self, hk, hk, hneg] at hx
        cases f true (g₁ x) <;> simp at hx
    · obtain ⟨_, _, ⟨x, hx⟩, _⟩ := hnonconst_not_eq_compl k
      have hind := indep_of_isBinComb_inputs (k := k) hc
        (fun y c ↦ by simp [Function.update, hjk]) hk
      exact hx ((hind x false).trans (hind x true).symm)
  rcases hu with rfl | ⟨j₁, rfl⟩ <;> rcases hv with rfl | ⟨j₂, rfl⟩
  · obtain ⟨_, _, ⟨x, hx⟩, _⟩ := hnonconst_not_eq_compl k
    have hind := indep_of_isBinComb_inputs (k := k) hcomb hk hk
    exact hx ((hind x false).trans (hind x true).symm)
  · exact haux j₂ (isBinComb_symm hcomb)
  · exact haux j₁ hcomb
  · obtain ⟨m, hm1, hm2⟩ := exists_unused_coord_of_input_pair j₁ j₂
    obtain ⟨_, _, ⟨x, hx⟩, _⟩ := hnonconst_not_eq_compl m
    have hind := indep_of_isBinComb_inputs (k := m) hcomb
      (fun y c ↦ by simp [Function.update, hm1.symm])
      (fun y c ↦ by simp [Function.update, hm2.symm])
    exact hx ((hind x false).trans (hind x true).symm)

private theorem not_three_gate_maj3 {g₀ g₁ g₂ : (Fin 3 → Bool) → Bool}
    (hg₀ : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g₀)
    (hg₁ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v g₁)
    (hg₂ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₁ ∨ u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₁ ∨ v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v g₂)
    (hm : g₂ = maj3Fn) : False := by
  subst hm
  obtain ⟨a, b, hab⟩ := hg₀
  obtain ⟨k, hka, hkb⟩ := exists_unused_coord_of_input_pair a b
  have hg₀_indep : ∀ x c, g₀ (Function.update x k c) = g₀ x :=
    indep_of_isBinComb_inputs hab
      (fun y c ↦ by simp [Function.update, hka.symm])
      (fun y c ↦ by simp [Function.update, hkb.symm])
  have hno2 : ∀ {u v : (Fin 3 → Bool) → Bool},
      (u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) →
      (v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) →
      IsBinComb u v maj3Fn → False := fun hu hv hc ↦
    not_two_gate_of_three_slices maj3_depends_all maj3_three_slices ⟨k, hg₀_indep⟩
      ⟨_, _, hu, hv, hc⟩
  have h_input_g1 : ∀ (i : Fin 3), IsBinComb (fun x ↦ x i) g₁ maj3Fn → False := by
    intro i ⟨f, hf⟩
    have h0 : ∃ x y : Fin 3 → Bool, x i = false ∧ y i = false ∧ maj3Fn x ≠ maj3Fn y := by
      fin_cases i
      · exact ⟨![false, false, false], ![false, true, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, false], ![true, false, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, false], ![true, true, false], rfl, rfl, by decide⟩
    have h1 : ∃ x y : Fin 3 → Bool, x i = true ∧ y i = true ∧ maj3Fn x ≠ maj3Fn y := by
      fin_cases i
      · exact ⟨![true, false, false], ![true, true, true], rfl, rfl, by decide⟩
      · exact ⟨![false, true, false], ![true, true, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, true], ![true, true, true], rfl, rfl, by decide⟩
    rcases eq_id_not_xor_xnor_of_nonconst_fibers hf h0 h1 with hid | hnot | hpos | hneg
    · rcases hg₁ with ⟨u₁, v₁, hu₁, hv₁, hcomb₁⟩
      have heq : g₁ = maj3Fn := funext hid
      rw [heq] at hcomb₁
      exact hno2 hu₁ hv₁ hcomb₁
    · rcases hg₁ with ⟨u₁, v₁, hu₁, hv₁, hcomb₁⟩
      have heq : (fun x ↦ !g₁ x) = maj3Fn := funext fun x ↦ by rw [hnot x, Bool.not_not]
      rw [← heq] at hno2
      exact hno2 hu₁ hv₁ (isBinComb_not hcomb₁)
    · exact not_two_gate_maj3_xor_input i false (fun x ↦ by simpa using hpos x)
        ⟨k, hg₀_indep⟩ hg₁
    · exact not_two_gate_maj3_xor_input i true (fun x ↦ by simpa using hneg x)
        ⟨k, hg₀_indep⟩ hg₁
  have h_g0_g1 : IsBinComb g₀ g₁ maj3Fn → False := by
    intro ⟨f, hf⟩
    obtain ⟨u₁, v₁, hu₁, hv₁, ⟨f₁, hf₁⟩⟩ := hg₁
    have hcases_pair : ∀ (w : (Fin 3 → Bool) → Bool),
        (w = g₀ ∨ ∃ j : Fin 3, w = fun x ↦ x j) →
        (∀ x, g₁ x = f₁ (x k) (w x)) ∨ (∀ x, g₁ x = f₁ (w x) (x k)) → False := by
      intro w hw hdir
      have hw_indep_or_k : (∀ x c, w (Function.update x k c) = w x) ∨ w = fun x ↦ x k := by
        rcases hw with rfl | ⟨j, rfl⟩
        · exact Or.inl hg₀_indep
        · by_cases hjk : j = k
          · exact Or.inr (by subst hjk; rfl)
          · exact Or.inl fun x c ↦ by simp [Function.update, hjk]
      rcases hw_indep_or_k with hwi | rfl
      · rcases hw with rfl | ⟨j, rfl⟩
        · have hcomb2 : IsBinComb w (fun x ↦ x k) maj3Fn := by
            rcases hdir with hd | hd
            · exact ⟨fun r s ↦ f r (f₁ s r), fun x ↦ by rw [hf, hd]⟩
            · exact ⟨fun r s ↦ f r (f₁ r s), fun x ↦ by rw [hf, hd]⟩
          exact hno2 (Or.inl rfl) (Or.inr ⟨k, rfl⟩) hcomb2
        · have hjk : j ≠ k := by
            intro h; subst h
            have := hwi ![false, false, false] true
            fin_cases j <;> simp at this
          obtain ⟨m, hmk, hmj⟩ := exists_unused_coord_of_input_pair k j
          let pt : Bool → Bool → (Fin 3 → Bool) := fun bj bm t ↦
            if t = j then bj else if t = m then bm else false
          have hpt_j : ∀ bj bm, pt bj bm j = bj := fun bj bm ↦ by simp [pt]
          have hpt_slice : ∀ bj bm c,
              maj3Fn (Function.update (pt bj bm) k c) =
                Cslib.Circuits.Boolean.maj3 bj bm c := by
            intro bj bm c
            fin_cases k <;> fin_cases j <;> fin_cases m
            all_goals try exact absurd rfl hjk
            all_goals try exact absurd rfl hmk
            all_goals try exact absurd rfl hmj
            all_goals cases bj <;> cases bm <;> cases c <;> decide
          have hg1_dep_jc : ∀ bj bm₁ bm₂ c,
              g₁ (Function.update (pt bj bm₁) k c) = g₁ (Function.update (pt bj bm₂) k c) := by
            intro bj bm₁ bm₂ c
            rcases hdir with hd | hd <;>
              simp [hd, Function.update_self, Function.update_of_ne hjk, hpt_j]
          have h0_const : ∀ b : Bool, f (g₀ (pt false false)) b = false := by
            have hne : g₁ (Function.update (pt false true) k false) ≠
                g₁ (Function.update (pt false true) k true) := by
              intro heq
              have hF := hf (Function.update (pt false true) k false)
              have hT := hf (Function.update (pt false true) k true)
              rw [hg₀_indep, heq] at hF
              rw [hg₀_indep] at hT
              rw [hpt_slice] at hF hT
              exact absurd (hF.trans hT.symm) (by decide)
            rw [hg1_dep_jc false true false false, hg1_dep_jc false true false true] at hne
            intro b
            have hF := hf (Function.update (pt false false) k false)
            have hT := hf (Function.update (pt false false) k true)
            rw [hg₀_indep, hpt_slice] at hF hT
            cases hA : g₁ (Function.update (pt false false) k false) <;>
              cases hB : g₁ (Function.update (pt false false) k true)
            · rw [hA, hB] at hne; exact absurd rfl hne
            · rw [hA] at hF; rw [hB] at hT
              cases b
              · exact hF.symm
              · exact hT.symm
            · rw [hA] at hF; rw [hB] at hT
              cases b
              · exact hT.symm
              · exact hF.symm
            · rw [hA, hB] at hne; exact absurd rfl hne
          have h1_const : ∀ b : Bool, f (g₀ (pt true true)) b = true := by
            have hne : g₁ (Function.update (pt true false) k false) ≠
                g₁ (Function.update (pt true false) k true) := by
              intro heq
              have hF := hf (Function.update (pt true false) k false)
              have hT := hf (Function.update (pt true false) k true)
              rw [hg₀_indep, heq] at hF
              rw [hg₀_indep] at hT
              rw [hpt_slice] at hF hT
              exact absurd (hF.trans hT.symm) (by decide)
            rw [hg1_dep_jc true false true false, hg1_dep_jc true false true true] at hne
            intro b
            have hF := hf (Function.update (pt true true) k false)
            have hT := hf (Function.update (pt true true) k true)
            rw [hg₀_indep, hpt_slice] at hF hT
            cases hA : g₁ (Function.update (pt true true) k false) <;>
              cases hB : g₁ (Function.update (pt true true) k true)
            · rw [hA, hB] at hne; exact absurd rfl hne
            · rw [hA] at hF; rw [hB] at hT
              cases b
              · exact hF.symm
              · exact hT.symm
            · rw [hA] at hF; rw [hB] at hT
              cases b
              · exact hT.symm
              · exact hF.symm
            · rw [hA, hB] at hne; exact absurd rfl hne
          have hall_const : ∀ a b₁ b₂ : Bool, f a b₁ = f a b₂ := by
            intro a b₁ b₂
            cases h0 : g₀ (pt false false) <;> cases h1 : g₀ (pt true true)
            · have hc0 := h0_const false; have hc1 := h1_const false
              rw [h0] at hc0; rw [h1] at hc1; exact absurd (hc0.symm.trans hc1) (by decide)
            · cases a
              · rw [← h0, h0_const, h0_const]
              · rw [← h1, h1_const, h1_const]
            · cases a
              · rw [← h1, h1_const, h1_const]
              · rw [← h0, h0_const, h0_const]
            · have hc0 := h0_const false; have hc1 := h1_const false
              rw [h0] at hc0; rw [h1] at hc1; exact absurd (hc0.symm.trans hc1) (by decide)
          obtain ⟨x, c, hne⟩ := maj3_depends_all k
          apply hne
          rw [hf, hf, hg₀_indep]
          exact hall_const _ _ _
      · have hcomb2 : IsBinComb g₀ (fun x ↦ x k) maj3Fn := by
          rcases hdir with hd | hd
          · exact ⟨fun r s ↦ f r (f₁ s s), fun x ↦ by rw [hf, hd]⟩
          · exact ⟨fun r s ↦ f r (f₁ s s), fun x ↦ by rw [hf, hd]⟩
        exact hno2 (Or.inl rfl) (Or.inr ⟨k, rfl⟩) hcomb2
    by_cases huk : u₁ = fun x ↦ x k
    · exact hcases_pair v₁ hv₁ (Or.inl fun x ↦ by rw [hf₁, huk])
    · by_cases hvk : v₁ = fun x ↦ x k
      · exact hcases_pair u₁ hu₁ (Or.inr fun x ↦ by rw [hf₁, hvk])
      · have hui : ∀ x c, u₁ (Function.update x k c) = u₁ x := by
          rcases hu₁ with rfl | ⟨j, rfl⟩
          · exact hg₀_indep
          · have hjk : j ≠ k := fun h ↦ huk (by subst h; rfl)
            intro x c; simp [Function.update, hjk]
        have hvi : ∀ x c, v₁ (Function.update x k c) = v₁ x := by
          rcases hv₁ with rfl | ⟨j, rfl⟩
          · exact hg₀_indep
          · have hjk : j ≠ k := fun h ↦ hvk (by subst h; rfl)
            intro x c; simp [Function.update, hjk]
        have hg1i : ∀ x c, g₁ (Function.update x k c) = g₁ x :=
          indep_of_isBinComb_inputs ⟨f₁, hf₁⟩ hui hvi
        obtain ⟨x, c, hne⟩ := maj3_depends_all k
        exact hne (indep_of_isBinComb_inputs ⟨f, hf⟩ hg₀_indep hg1i x c)
  obtain ⟨u, v, hu, hv, hcomb⟩ := hg₂
  rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
  · rcases hcomb with ⟨f, hf⟩
    rcases hg₁ with ⟨u₁, v₁, hu₁, hv₁, ⟨f₁, hf₁⟩⟩
    exact hno2 hu₁ hv₁ ⟨fun a b ↦ f (f₁ a b) (f₁ a b), fun x ↦ by rw [hf, hf₁]⟩
  · rcases hv' with rfl | ⟨i, rfl⟩
    · exact h_g0_g1 (isBinComb_symm hcomb)
    · exact h_input_g1 i (isBinComb_symm hcomb)
  · rcases hu' with rfl | ⟨i, rfl⟩
    · exact h_g0_g1 hcomb
    · exact h_input_g1 i hcomb
  · exact hno2 hu' hv' hcomb

private theorem program_le3_no_maj3 {g : ℕ} (hg : g ≤ 3)
    (p : Program (fullSignature 2 Bool) 3 g) (w : Wire 3 g) :
    p.wireFunction fullInterpretation w ≠ maj3Fn := by
  intro heq
  cases p with
  | empty =>
    cases w with
    | input i =>
      obtain ⟨k, hki, _⟩ := exists_unused_coord_of_input_pair i i
      obtain ⟨x, b, hne⟩ := maj3_depends_all k
      apply hne
      rw [← heq]
      simp [Program.wireFunction_input, Function.update, hki.symm]
    | gate j => exact Fin.elim0 j
  | gate p0 l0 =>
    have hw0 : ∀ u : Wire 3 0,
        ∃ i : Fin 3,
          (Program.empty : Program (fullSignature 2 Bool) 3 0).wireFunction fullInterpretation u =
            fun x ↦ x i := by
      intro u; cases u with | input i => exact ⟨i, rfl⟩ | gate j => exact Fin.elim0 j
    cases p0 with
    | empty =>
      obtain ⟨a0, b0, h0⟩ := line_eval_isBinComb .empty l0
      obtain ⟨i0, hi0⟩ := hw0 a0
      obtain ⟨j0, hj0⟩ := hw0 b0
      set f0 := (Program.empty.gate l0).gateFunction fullInterpretation (Fin.last 0)
      have hf0 : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) f0 :=
        ⟨i0, j0, by rw [← hi0, ← hj0]; exact h0⟩
      cases w with
      | input i =>
        exact not_three_gate_maj3 hf0
          ⟨_, _, Or.inr ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩, ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩
          ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩), ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩
          heq
      | gate j =>
        have hj : j = Fin.last 0 := Fin.ext (by omega)
        subst hj
        exact not_three_gate_maj3 hf0
          ⟨_, _, Or.inr ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩, ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩
          ⟨_, _, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩
          heq
    | gate p0' l0' =>
      cases p0' with
      | empty =>
        obtain ⟨a1, b1, h1⟩ := line_eval_isBinComb .empty l0'
        obtain ⟨i1, hi1⟩ := hw0 a1
        obtain ⟨j1, hj1⟩ := hw0 b1
        set q0 := Program.empty.gate l0'
        set g0Fn := q0.gateFunction fullInterpretation (Fin.last 0)
        set g1Fn := (q0.gate l0).gateFunction fullInterpretation (Fin.last 1)
        have hg0_ok : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g0Fn :=
          ⟨i1, j1, by rw [← hi1, ← hj1]; exact h1⟩
        have hw1 : ∀ u : Wire 3 1,
            q0.wireFunction fullInterpretation u = g0Fn ∨
              ∃ i : Fin 3, q0.wireFunction fullInterpretation u = fun x ↦ x i := by
          intro u; cases u with
          | input i => exact Or.inr ⟨i, rfl⟩
          | gate j =>
            have hj : j = Fin.last 0 := Fin.ext (by omega)
            subst hj; exact Or.inl rfl
        obtain ⟨u1, v1, huv1⟩ := line_eval_isBinComb q0 l0
        have hg1_ok : ∃ u v : (Fin 3 → Bool) → Bool,
            (u = g0Fn ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
            (v = g0Fn ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
            IsBinComb u v g1Fn := ⟨_, _, hw1 u1, hw1 v1, huv1⟩
        have hwire2 : (q0.gate l0).wireFunction fullInterpretation w = g1Fn ∨
            (q0.gate l0).wireFunction fullInterpretation w = g0Fn ∨
            ∃ i : Fin 3, (q0.gate l0).wireFunction fullInterpretation w = fun x ↦ x i := by
          cases w with
          | input i => exact Or.inr (Or.inr ⟨i, rfl⟩)
          | gate j =>
            fin_cases j
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        exact not_three_gate_maj3 hg0_ok hg1_ok
          ⟨_, _, hwire2, hwire2, ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩ heq
      | gate p0'' l0'' =>
        cases p0'' with
        | empty =>
          set q0 := Program.empty.gate l0''
          set q1 := q0.gate l0'
          set q2 := q1.gate l0
          set g0Fn := q0.gateFunction fullInterpretation (Fin.last 0)
          set g1Fn := q1.gateFunction fullInterpretation (Fin.last 1)
          obtain ⟨a0'', b0'', h0''⟩ := line_eval_isBinComb .empty l0''
          obtain ⟨i0'', hi0''⟩ := hw0 a0''
          obtain ⟨j0'', hj0''⟩ := hw0 b0''
          have hg0_ok : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g0Fn :=
            ⟨i0'', j0'', by rw [← hi0'', ← hj0'']; exact h0''⟩
          have hw1 : ∀ u : Wire 3 1,
              q0.wireFunction fullInterpretation u = g0Fn ∨
                ∃ i : Fin 3, q0.wireFunction fullInterpretation u = fun x ↦ x i := by
            intro u; cases u with
            | input i => exact Or.inr ⟨i, rfl⟩
            | gate j =>
              have hj : j = Fin.last 0 := Fin.ext (by omega)
              subst hj; exact Or.inl rfl
          obtain ⟨u1, v1, huv1⟩ := line_eval_isBinComb q0 l0'
          have hg1_ok : ∃ u v : (Fin 3 → Bool) → Bool,
              (u = g0Fn ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
              (v = g0Fn ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
              IsBinComb u v g1Fn := ⟨_, _, hw1 u1, hw1 v1, huv1⟩
          have hw2 : ∀ u : Wire 3 2,
              q1.wireFunction fullInterpretation u = g1Fn ∨
                q1.wireFunction fullInterpretation u = g0Fn ∨
                ∃ i : Fin 3, q1.wireFunction fullInterpretation u = fun x ↦ x i := by
            intro u; cases u with
            | input i => exact Or.inr (Or.inr ⟨i, rfl⟩)
            | gate j =>
              fin_cases j
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
          obtain ⟨u2, v2, huv2⟩ := line_eval_isBinComb q1 l0
          cases w with
          | input i =>
            exact not_three_gate_maj3 hg0_ok hg1_ok
              ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩),
                ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩ heq
          | gate j =>
            fin_cases j
            · exact not_three_gate_maj3 hg0_ok hg1_ok
                ⟨_, _, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl),
                  ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩ heq
            · exact not_three_gate_maj3 hg0_ok hg1_ok
                ⟨_, _, Or.inl rfl, Or.inl rfl, ⟨fun a _ ↦ a, fun _ ↦ rfl⟩⟩ heq
            · exact not_three_gate_maj3 hg0_ok hg1_ok ⟨_, _, hw2 u2, hw2 v2, huv2⟩ heq
        | gate _ _ => omega

private theorem two_gate_parity3_first_gate {g₀ : (Fin 3 → Bool) → Bool}
    (hg₀ : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g₀)
    (hg₁ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v parity3Fn) :
    ∃ a b : Fin 3, a ≠ b ∧
      ((∀ x, g₀ x = (x a ^^ x b)) ∨ (∀ x, g₀ x = !(x a ^^ x b))) := by
  obtain ⟨i, j, hij⟩ := hg₀
  obtain ⟨k, hki, hkj⟩ := exists_unused_coord_of_input_pair i j
  have hg₀_indep : ∀ x c, g₀ (Function.update x k c) = g₀ x :=
    indep_of_isBinComb_inputs hij
      (fun y c ↦ by simp [Function.update, hki.symm])
      (fun y c ↦ by simp [Function.update, hkj.symm])
  obtain ⟨u, v, hu, hv, hcomb⟩ := hg₁
  have haux : ∀ (m : Fin 3), IsBinComb (fun x ↦ x m) g₀ parity3Fn →
      ∃ a b : Fin 3, a ≠ b ∧
        ((∀ x, g₀ x = (x a ^^ x b)) ∨ (∀ x, g₀ x = !(x a ^^ x b))) := by
    intro m ⟨f, hf⟩
    have hmk : m = k := by
      by_contra hne
      obtain ⟨x, c, hc⟩ := parity3_depends_all k
      exact hc (indep_of_isBinComb_inputs ⟨f, hf⟩
        (fun y d ↦ by simp [Function.update, hne]) hg₀_indep x c)
    subst m
    have h0 : ∃ x y : Fin 3 → Bool, x k = false ∧ y k = false ∧ parity3Fn x ≠ parity3Fn y := by
      fin_cases k
      · exact ⟨![false, false, false], ![false, false, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, false], ![false, false, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, false], ![false, true, false], rfl, rfl, by decide⟩
    have h1 : ∃ x y : Fin 3 → Bool, x k = true ∧ y k = true ∧ parity3Fn x ≠ parity3Fn y := by
      fin_cases k
      · exact ⟨![true, false, false], ![true, false, true], rfl, rfl, by decide⟩
      · exact ⟨![false, true, false], ![false, true, true], rfl, rfl, by decide⟩
      · exact ⟨![false, false, true], ![false, true, true], rfl, rfl, by decide⟩
    rcases eq_id_not_xor_xnor_of_nonconst_fibers hf h0 h1 with hid | hnot | hpos | hneg
    · obtain ⟨x, c, hc⟩ := parity3_depends_all k
      exact absurd (by rw [← hid, ← hid]; exact hg₀_indep x c) hc
    · obtain ⟨x, c, hc⟩ := parity3_depends_all k
      have heq : (!parity3Fn (Function.update x k c)) = !parity3Fn x := by
        rw [← hnot, ← hnot]; exact hg₀_indep x c
      exact absurd (Bool.not_inj heq) hc
    · fin_cases k
      · refine ⟨1, 2, by decide, Or.inl fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hpos]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
      · refine ⟨0, 2, by decide, Or.inl fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hpos]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
      · refine ⟨0, 1, by decide, Or.inl fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hpos]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
    · fin_cases k
      · refine ⟨1, 2, by decide, Or.inr fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hneg]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
      · refine ⟨0, 2, by decide, Or.inr fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hneg]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
      · refine ⟨0, 1, by decide, Or.inr fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hneg]; cases x0 <;> cases x1 <;> cases x2 <;> rfl
  rcases hu with rfl | ⟨m₁, rfl⟩ <;> rcases hv with rfl | ⟨m₂, rfl⟩
  · obtain ⟨x, c, hc⟩ := parity3_depends_all k
    exact absurd (indep_of_isBinComb_inputs hcomb hg₀_indep hg₀_indep x c) hc
  · exact haux m₂ (isBinComb_symm hcomb)
  · exact haux m₁ hcomb
  · obtain ⟨m, hm1, hm2⟩ := exists_unused_coord_of_input_pair m₁ m₂
    obtain ⟨x, c, hc⟩ := parity3_depends_all m
    exact absurd (indep_of_isBinComb_inputs hcomb
      (fun y d ↦ by simp [Function.update, hm1.symm])
      (fun y d ↦ by simp [Function.update, hm2.symm]) x c) hc

private theorem bool_xor_and_left (a b m : Bool) :
    ((a ^^ b) && m) = ((a && m) ^^ (b && m)) := by
  cases a <;> cases b <;> cases m <;> rfl

private theorem bool_xor6_rearrange (a b c d e f : Bool) :
    ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem exists_nonzero_ker_vec (m10 m11 m12 m20 m21 m22 : Bool) :
    ∃ d0 d1 d2 : Bool, (d0 || d1 || d2) = true ∧
      ((d0 && m10) ^^ (d1 && m11) ^^ (d2 && m12)) = false ∧
      ((d0 && m20) ^^ (d1 && m21) ^^ (d2 && m22)) = false := by
  revert m10 m11 m12 m20 m21 m22
  decide

private theorem exists_shift_break (d0 d1 d2 w0 w1 w2 : Bool)
    (hor : (d0 || d1 || d2) = true) (hand : (d0 && d1 && d2) = false) :
    ∃ x0 x1 x2 : Bool,
      (Cslib.Circuits.Boolean.maj3 x0 x1 x2 ^^ ((x0 && w0) ^^ (x1 && w1) ^^ (x2 && w2))) ≠
        (Cslib.Circuits.Boolean.maj3 (x0 ^^ d0) (x1 ^^ d1) (x2 ^^ d2) ^^
          (((x0 ^^ d0) && w0) ^^ ((x1 ^^ d1) && w1) ^^ ((x2 ^^ d2) && w2))) := by
  revert d0 d1 d2 w0 w1 w2 hor hand
  decide

private theorem not_two_more_gates_from_affine_to_maj3 (a b : Fin 3) (hab : a ≠ b)
    {g₀ g₁ g₂ : (Fin 3 → Bool) → Bool}
    (hg₀ : (∀ x, g₀ x = (x a ^^ x b)) ∨ (∀ x, g₀ x = !(x a ^^ x b)))
    (hg₁ : g₁ = parity3Fn)
    (hg₂ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₁ ∨ u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₁ ∨ v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v g₂)
    (hg₃ : ∃ u v : (Fin 3 → Bool) → Bool,
      (u = g₂ ∨ u = g₁ ∨ u = g₀ ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
      (v = g₂ ∨ v = g₁ ∨ v = g₀ ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
      IsBinComb u v maj3Fn) : False := by
  subst hg₁
  let isWire : ((Fin 3 → Bool) → Bool) → Prop :=
    fun w ↦ w = parity3Fn ∨ w = g₀ ∨ ∃ i : Fin 3, w = fun x ↦ x i
  let baseFn : Fin 5 → (Fin 3 → Bool) → Bool
    | ⟨0, _⟩ => fun x ↦ x 0
    | ⟨1, _⟩ => fun x ↦ x 1
    | ⟨2, _⟩ => fun x ↦ x 2
    | ⟨3, _⟩ => fun x ↦ x a ^^ x b
    | ⟨4, _⟩ => parity3Fn
  have hwire_rep : ∀ w, isWire w →
      ∃ (t : Fin 5) (neg : Bool), ∀ x, w x = (neg ^^ baseFn t x) := by
    intro w hw
    rcases hw with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨4, false, fun x ↦ (Bool.false_xor (parity3Fn x)).symm⟩
    · rcases hg₀ with hpos | hneg
      · exact ⟨3, false, fun x ↦ by simpa [baseFn] using hpos x⟩
      · exact ⟨3, true, fun x ↦ by simpa [baseFn] using hneg x⟩
    · fin_cases i
      · exact ⟨0, false, fun x ↦ (Bool.false_xor (x 0)).symm⟩
      · exact ⟨1, false, fun x ↦ (Bool.false_xor (x 1)).symm⟩
      · exact ⟨2, false, fun x ↦ (Bool.false_xor (x 2)).symm⟩
  have hfibers : ∀ (t : Fin 5),
      (∃ x y : Fin 3 → Bool, baseFn t x = false ∧ baseFn t y = false ∧ maj3Fn x ≠ maj3Fn y) ∧
      (∃ x y : Fin 3 → Bool, baseFn t x = true ∧ baseFn t y = true ∧ maj3Fn x ≠ maj3Fn y) := by
    intro t
    fin_cases t
    · exact ⟨⟨![false, false, false], ![false, true, true], rfl, rfl, by decide⟩,
        ⟨![true, false, false], ![true, true, true], rfl, rfl, by decide⟩⟩
    · exact ⟨⟨![false, false, false], ![true, false, true], rfl, rfl, by decide⟩,
        ⟨![false, true, false], ![true, true, true], rfl, rfl, by decide⟩⟩
    · exact ⟨⟨![false, false, false], ![true, true, false], rfl, rfl, by decide⟩,
        ⟨![false, false, true], ![true, true, true], rfl, rfl, by decide⟩⟩
    · fin_cases a <;> fin_cases b
      all_goals try exact absurd rfl hab
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![true, false, false], ![true, false, true], rfl, rfl, by decide⟩⟩
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![true, false, false], ![true, true, false], rfl, rfl, by decide⟩⟩
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![true, false, false], ![true, false, true], rfl, rfl, by decide⟩⟩
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![false, true, false], ![true, true, false], rfl, rfl, by decide⟩⟩
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![true, false, false], ![true, true, false], rfl, rfl, by decide⟩⟩
      · exact ⟨⟨![false, false, false], ![true, true, true], rfl, rfl, by decide⟩,
          ⟨![false, true, false], ![true, true, false], rfl, rfl, by decide⟩⟩
    · exact ⟨⟨![false, false, false], ![false, true, true], rfl, rfl, by decide⟩,
        ⟨![true, false, false], ![true, true, true], rfl, rfl, by decide⟩⟩
  have hno_step : ∀ (t₁ t₂ tw : Fin 5),
      ∃ x y : Fin 3 → Bool,
        baseFn t₁ x = baseFn t₁ y ∧ baseFn t₂ x = baseFn t₂ y ∧
          (maj3Fn x ^^ baseFn tw x) ≠ (maj3Fn y ^^ baseFn tw y) := by
    intro t₁ t₂ tw
    let mask : Fin 5 → Fin 3 → Bool
      | ⟨0, _⟩ => ![true, false, false]
      | ⟨1, _⟩ => ![false, true, false]
      | ⟨2, _⟩ => ![false, false, true]
      | ⟨3, _⟩ => fun i ↦ decide (i = a) ^^ decide (i = b)
      | ⟨4, _⟩ => ![true, true, true]
    have hbase_dot : ∀ (t : Fin 5) (x : Fin 3 → Bool),
        baseFn t x =
          ((x 0 && mask t 0) ^^ (x 1 && mask t 1) ^^ (x 2 && mask t 2)) := by
      intro t x
      fin_cases t
      · cases h0 : x 0 <;> simp [baseFn, mask, h0]
      · cases h1 : x 1 <;> simp [baseFn, mask, h1]
      · cases h2 : x 2 <;> simp [baseFn, mask, h2]
      · fin_cases a <;> fin_cases b
        all_goals try exact absurd rfl hab
        all_goals
          cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
            simp [baseFn, mask, h0, h1, h2]
      · cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
          simp [baseFn, mask, parity3Fn, h0, h1, h2]
    have hshift_eq : ∀ (t : Fin 5) (x δ : Fin 3 → Bool),
        baseFn t δ = false → baseFn t (fun i ↦ x i ^^ δ i) = baseFn t x := by
      intro t x δ hδ
      rw [hbase_dot] at hδ
      rw [hbase_dot, hbase_dot]
      simp only [bool_xor_and_left]
      rw [bool_xor6_rearrange, hδ, Bool.xor_false]
    have hker : ∃ δ : Fin 3 → Bool, δ ≠ ![false, false, false] ∧ δ ≠ ![true, true, true] ∧
        baseFn t₁ δ = false ∧ baseFn t₂ δ = false := by
      have h111 : ∀ t : Fin 5, baseFn t ![true, true, true] = false ↔ t = 3 := by
        intro t
        fin_cases t
        · simp [baseFn]
        · simp [baseFn]
        · simp [baseFn]
        · refine iff_of_true ?_ rfl
          dsimp only [baseFn]
          fin_cases a <;> fin_cases b <;> rfl
        · simp [baseFn, parity3Fn]
      by_cases h33 : t₁ = 3 ∧ t₂ = 3
      · rcases h33 with ⟨rfl, rfl⟩
        obtain ⟨c, hca, hcb⟩ := exists_unused_coord_of_input_pair a b
        refine ⟨fun i ↦ decide (i = c), ?_, ?_, ?_, ?_⟩
        · intro heq
          have := congrFun heq c
          fin_cases c <;> simp at this
        · intro heq
          have htrue : ![true, true, true] a = true := by fin_cases a <;> rfl
          have h := congrFun heq a
          rw [htrue] at h
          simp [hca.symm] at h
        · simp [baseFn, hca.symm, hcb.symm]
        · simp [baseFn, hca.symm, hcb.symm]
      · obtain ⟨d0, d1, d2, hne, hδ1, hδ2⟩ :=
          exists_nonzero_ker_vec (mask t₁ 0) (mask t₁ 1) (mask t₁ 2)
            (mask t₂ 0) (mask t₂ 1) (mask t₂ 2)
        let δ : Fin 3 → Bool := ![d0, d1, d2]
        have hδne : δ ≠ ![false, false, false] := by
          intro heq
          have h0 : d0 = false := congrFun heq 0
          have h1 : d1 = false := congrFun heq 1
          have h2 : d2 = false := congrFun heq 2
          simp [h0, h1, h2] at hne
        have hb1 : baseFn t₁ δ = false := by rw [hbase_dot]; exact hδ1
        have hb2 : baseFn t₂ δ = false := by rw [hbase_dot]; exact hδ2
        refine ⟨δ, hδne, ?_, hb1, hb2⟩
        intro h111eq
        rw [h111eq] at hb1 hb2
        exact h33 ⟨(h111 t₁).1 hb1, (h111 t₂).1 hb2⟩
    obtain ⟨δ, hδne0, hδne1, hδ1, hδ2⟩ := hker
    have hshift_break :
        ∃ x : Fin 3 → Bool,
          (maj3Fn x ^^ baseFn tw x) ≠
            (maj3Fn (fun i ↦ x i ^^ δ i) ^^ baseFn tw (fun i ↦ x i ^^ δ i)) := by
      have hor : (δ 0 || δ 1 || δ 2) = true := by
        cases h0 : δ 0 <;> cases h1 : δ 1 <;> cases h2 : δ 2
        · exfalso; apply hδne0; funext i; fin_cases i <;> simp [h0, h1, h2]
        all_goals rfl
      have hand : (δ 0 && δ 1 && δ 2) = false := by
        cases h0 : δ 0 <;> cases h1 : δ 1 <;> cases h2 : δ 2
        all_goals try rfl
        exfalso; apply hδne1; funext i; fin_cases i <;> simp [h0, h1, h2]
      obtain ⟨x0, x1, x2, hx⟩ :=
        exists_shift_break (δ 0) (δ 1) (δ 2) (mask tw 0) (mask tw 1) (mask tw 2) hor hand
      refine ⟨![x0, x1, x2], ?_⟩
      rw [hbase_dot tw, hbase_dot tw]
      exact hx
    obtain ⟨x, hx⟩ := hshift_break
    exact ⟨x, fun i ↦ x i ^^ δ i, (hshift_eq t₁ x δ hδ1).symm,
      (hshift_eq t₂ x δ hδ2).symm, hx⟩
  have hnot_both_wire : ∀ u v, isWire u → isWire v → IsBinComb u v maj3Fn → False := by
    intro u v hu hv hcomb
    obtain ⟨c, hca, hcb⟩ := exists_unused_coord_of_input_pair a b
    have hg0_bin : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g₀ := by
      rcases hg₀ with hpos | hneg
      · exact ⟨a, b, fun r s ↦ r ^^ s, hpos⟩
      · exact ⟨a, b, fun r s ↦ !(r ^^ s), hneg⟩
    have hg1_bin : ∃ u₁ v₁ : (Fin 3 → Bool) → Bool,
        (u₁ = g₀ ∨ ∃ i : Fin 3, u₁ = fun x ↦ x i) ∧
        (v₁ = g₀ ∨ ∃ i : Fin 3, v₁ = fun x ↦ x i) ∧
        IsBinComb u₁ v₁ parity3Fn := by
      refine ⟨g₀, fun x ↦ x c, Or.inl rfl, Or.inr ⟨c, rfl⟩, ?_⟩
      rcases hg₀ with hpos | hneg
      · refine ⟨fun r s ↦ r ^^ s, fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hpos]
        fin_cases a <;> fin_cases b <;> fin_cases c
        all_goals try exact absurd rfl hab
        all_goals try exact absurd rfl hca
        all_goals try exact absurd rfl hcb
        all_goals (cases x0 <;> cases x1 <;> cases x2 <;> rfl)
      · refine ⟨fun r s ↦ !(r ^^ s), fun x ↦ ?_⟩
        obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, x = ![x0, x1, x2] :=
          ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
        rw [hneg]
        fin_cases a <;> fin_cases b <;> fin_cases c
        all_goals try exact absurd rfl hab
        all_goals try exact absurd rfl hca
        all_goals try exact absurd rfl hcb
        all_goals (cases x0 <;> cases x1 <;> cases x2 <;> rfl)
    exact not_three_gate_maj3 hg0_bin hg1_bin ⟨u, v, hu, hv, hcomb⟩ rfl
  obtain ⟨u₂, v₂, hu₂, hv₂, ⟨f₂, hf₂⟩⟩ := hg₂
  obtain ⟨u₃, v₃, hu₃, hv₃, hcomb₃⟩ := hg₃
  have hstep_g2_wire : ∀ w, isWire w → IsBinComb w g₂ maj3Fn → False := by
    intro w hw ⟨f₃, hf₃⟩
    obtain ⟨tw, nw, htw⟩ := hwire_rep w hw
    obtain ⟨h0, h1⟩ := hfibers tw
    have hw0 : ∃ x y, w x = false ∧ w y = false ∧ maj3Fn x ≠ maj3Fn y := by
      cases nw
      · rcases h0 with ⟨x, y, hx, hy, hne⟩
        exact ⟨x, y, by simpa [htw] using hx, by simpa [htw] using hy, hne⟩
      · rcases h1 with ⟨x, y, hx, hy, hne⟩
        exact ⟨x, y, by simpa [htw] using hx, by simpa [htw] using hy, hne⟩
    have hw1 : ∃ x y, w x = true ∧ w y = true ∧ maj3Fn x ≠ maj3Fn y := by
      cases nw
      · rcases h1 with ⟨x, y, hx, hy, hne⟩
        exact ⟨x, y, by simpa [htw] using hx, by simpa [htw] using hy, hne⟩
      · rcases h0 with ⟨x, y, hx, hy, hne⟩
        exact ⟨x, y, by simpa [htw] using hx, by simpa [htw] using hy, hne⟩
    obtain ⟨t₁, n₁, ht₁⟩ := hwire_rep u₂ hu₂
    obtain ⟨t₂, n₂, ht₂⟩ := hwire_rep v₂ hv₂
    obtain ⟨x, y, hxy1, hxy2, hneq⟩ := hno_step t₁ t₂ tw
    have hg2_eq : g₂ x = g₂ y := by
      rw [hf₂, hf₂, ht₁, ht₁, ht₂, ht₂, hxy1, hxy2]
    rcases eq_id_not_xor_xnor_of_nonconst_fibers hf₃ hw0 hw1 with hid | hnot | hpos | hneg
    · exact hnot_both_wire u₂ v₂ hu₂ hv₂ ⟨f₂, fun z ↦ (hid z).symm.trans (hf₂ z)⟩
    · exact hnot_both_wire u₂ v₂ hu₂ hv₂
        ⟨fun r s ↦ !(f₂ r s), fun z ↦ by dsimp only; rw [← hf₂ z, hnot z, Bool.not_not]⟩
    · have hxy := (hpos x).symm.trans (hg2_eq.trans (hpos y))
      rw [htw, htw] at hxy
      have hcancel : ∀ a b c d n : Bool,
          (a ^^ (n ^^ b)) = (c ^^ (n ^^ d)) → (a ^^ b) = (c ^^ d) := by decide
      exact hneq (hcancel _ _ _ _ nw hxy)
    · have hxy := (hneg x).symm.trans (hg2_eq.trans (hneg y))
      rw [htw, htw] at hxy
      have hcancel : ∀ a b c d n : Bool,
          (!(a ^^ (n ^^ b))) = (!(c ^^ (n ^^ d))) → (a ^^ b) = (c ^^ d) := by decide
      exact hneq (hcancel _ _ _ _ nw hxy)
  rcases hu₃ with rfl | hu₃' <;> rcases hv₃ with rfl | hv₃'
  · rcases hcomb₃ with ⟨f₃, hf₃⟩
    exact hnot_both_wire u₂ v₂ hu₂ hv₂
      ⟨fun r s ↦ f₃ (f₂ r s) (f₂ r s), fun x ↦ by rw [hf₃, hf₂]⟩
  · exact hstep_g2_wire v₃ hv₃' (isBinComb_symm hcomb₃)
  · exact hstep_g2_wire u₃ hu₃' hcomb₃
  · exact hnot_both_wire u₃ v₃ hu₃' hv₃' hcomb₃

/-- Any 1-bit CSA circuit over `Cslib.Circuits.fullSignature 2 Bool` (all 16 binary Boolean
operations and constants) requires at least 5 gates (`main.tex:389`, citing Knuth Vol. 4A
§7.1.2). -/
theorem csa_circuit_size_ge_five (c : Circuit (fullSignature 2 Bool) 3 2)
    (hc : c.Computes fullInterpretation csaBitFn) : 5 ≤ c.size := by
  by_contra hlt
  have hw_low : c.program.wireFunction fullInterpretation (c.outputs 0) = parity3Fn := by
    funext x
    have h := congrFun (hc x) 0
    rw [circuit_eval_eq_wireFunction] at h
    exact h
  have hw_high : c.program.wireFunction fullInterpretation (c.outputs 1) = maj3Fn := by
    funext x
    have h := congrFun (hc x) 1
    rw [circuit_eval_eq_wireFunction] at h
    simpa [csaBitFn, csaBitHigh_eq_maj3, maj3Fn] using h
  by_cases hle3 : c.size ≤ 3
  · exact program_le3_no_maj3 hle3 c.program (c.outputs 1) hw_high
  have hsize4 : c.size = 4 := by omega
  cases c with
  | @mk sz prog outs =>
  dsimp only at hsize4 hw_low hw_high
  subst hsize4
  cases prog with
  | gate p3 l3 =>
    cases p3 with
    | gate p2 l2 =>
      cases p2 with
      | gate p1 l1 =>
        cases p1 with
        | gate p0 l0 =>
          cases p0 with
          | empty =>
            set q0 := Program.empty.gate l0
            set q1 := q0.gate l1
            set q2 := q1.gate l2
            set q3 := q2.gate l3
            set g0 := q0.gateFunction fullInterpretation (Fin.last 0)
            set g1 := q1.gateFunction fullInterpretation (Fin.last 1)
            set g2 := q2.gateFunction fullInterpretation (Fin.last 2)
            set g3 := q3.gateFunction fullInterpretation (Fin.last 3)
            have hw0 : ∀ u : Wire 3 0,
                ∃ i : Fin 3,
                  (Program.empty : Program (fullSignature 2 Bool) 3 0).wireFunction
                    fullInterpretation u = fun x ↦ x i := by
              intro u; cases u with | input i => exact ⟨i, rfl⟩ | gate j => exact Fin.elim0 j
            have hw1 : ∀ u : Wire 3 1,
                q0.wireFunction fullInterpretation u = g0 ∨
                  ∃ i : Fin 3, q0.wireFunction fullInterpretation u = fun x ↦ x i := by
              intro u; cases u with
              | input i => exact Or.inr ⟨i, rfl⟩
              | gate j =>
                have : j = Fin.last 0 := Fin.ext (by omega)
                subst this; exact Or.inl rfl
            have hw2 : ∀ u : Wire 3 2,
                q1.wireFunction fullInterpretation u = g1 ∨
                  q1.wireFunction fullInterpretation u = g0 ∨
                  ∃ i : Fin 3, q1.wireFunction fullInterpretation u = fun x ↦ x i := by
              intro u; cases u with
              | input i => exact Or.inr (Or.inr ⟨i, rfl⟩)
              | gate j =>
                fin_cases j
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
            have hw3 : ∀ u : Wire 3 3,
                q2.wireFunction fullInterpretation u = g2 ∨
                  q2.wireFunction fullInterpretation u = g1 ∨
                  q2.wireFunction fullInterpretation u = g0 ∨
                  ∃ i : Fin 3, q2.wireFunction fullInterpretation u = fun x ↦ x i := by
              intro u; cases u with
              | input i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
              | gate j =>
                fin_cases j
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
            obtain ⟨a0, b0, h0⟩ := line_eval_isBinComb .empty l0
            obtain ⟨i0, hi0⟩ := hw0 a0
            obtain ⟨j0, hj0⟩ := hw0 b0
            have hg0 : ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) g0 :=
              ⟨i0, j0, by rw [← hi0, ← hj0]; exact h0⟩
            obtain ⟨a1, b1, h1⟩ := line_eval_isBinComb q0 l1
            have hg1 : ∃ u v : (Fin 3 → Bool) → Bool,
                (u = g0 ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
                (v = g0 ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
                IsBinComb u v g1 := ⟨_, _, hw1 a1, hw1 b1, h1⟩
            obtain ⟨a2, b2, h2⟩ := line_eval_isBinComb q1 l2
            have hg2 : ∃ u v : (Fin 3 → Bool) → Bool,
                (u = g1 ∨ u = g0 ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
                (v = g1 ∨ v = g0 ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
                IsBinComb u v g2 := ⟨_, _, hw2 a2, hw2 b2, h2⟩
            obtain ⟨a3, b3, h3⟩ := line_eval_isBinComb q2 l3
            have hg3 : ∃ u v : (Fin 3 → Bool) → Bool,
                (u = g2 ∨ u = g1 ∨ u = g0 ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
                (v = g2 ∨ v = g1 ∨ v = g0 ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
                IsBinComb u v g3 := ⟨_, _, hw3 a3, hw3 b3, h3⟩
            have hmaj_g3 : g3 = maj3Fn := by
              cases hout1 : outs 1 with
              | input i =>
                rw [hout1] at hw_high
                exact absurd hw_high (program_le3_no_maj3 (le_refl 3) q2 (.input i))
              | gate j =>
                rw [hout1] at hw_high
                fin_cases j
                · exact absurd hw_high (program_le3_no_maj3 (le_refl 3) q2 (.gate 0))
                · exact absurd hw_high (program_le3_no_maj3 (le_refl 3) q2 (.gate 1))
                · exact absurd hw_high (program_le3_no_maj3 (le_refl 3) q2 (.gate 2))
                · exact hw_high
            have hg0_indep : ∃ k : Fin 3, ∀ x c, g0 (Function.update x k c) = g0 x := by
              obtain ⟨k, hki, hkj⟩ := exists_unused_coord_of_input_pair i0 j0
              have hg0_bin : IsBinComb (fun x ↦ x i0) (fun x ↦ x j0) g0 := by
                rw [← hi0, ← hj0]; exact h0
              exact ⟨k, indep_of_isBinComb_inputs hg0_bin
                (fun y c ↦ by simp [Function.update, hki.symm])
                (fun y c ↦ by simp [Function.update, hkj.symm])⟩
            cases hout0 : outs 0 with
            | input i =>
              rw [hout0] at hw_low
              obtain ⟨k, hki, _⟩ := exists_unused_coord_of_input_pair i i
              obtain ⟨x, c, hc'⟩ := parity3_depends_all k
              apply hc'
              rw [← hw_low]
              simp [Program.wireFunction_input, Function.update, hki.symm]
            | gate j =>
              rw [hout0] at hw_low
              fin_cases j
              · obtain ⟨k, hk⟩ := hg0_indep
                obtain ⟨x, c, hc'⟩ := parity3_depends_all k
                have hg0_eq : g0 = parity3Fn := hw_low
                exact hc' (by rw [← hg0_eq]; exact hk x c)
              · have hg1_eq : g1 = parity3Fn := hw_low
                have hg1' : ∃ u v : (Fin 3 → Bool) → Bool,
                    (u = g0 ∨ ∃ i : Fin 3, u = fun x ↦ x i) ∧
                    (v = g0 ∨ ∃ i : Fin 3, v = fun x ↦ x i) ∧
                    IsBinComb u v parity3Fn := by rwa [hg1_eq] at hg1
                obtain ⟨a, b, hab, hgab⟩ := two_gate_parity3_first_gate hg0 hg1'
                rw [hmaj_g3] at hg3
                exact not_two_more_gates_from_affine_to_maj3 a b hab hgab hg1_eq hg2 hg3
              · have hg2_eq : g2 = parity3Fn := hw_low
                rw [hmaj_g3, hg2_eq] at hg3
                obtain ⟨u, v, hu, hv, hcomb⟩ := hg3
                have h_par_wire : ∀ w,
                    (w = g1 ∨ w = g0 ∨ ∃ i : Fin 3, w = fun x ↦ x i) →
                    IsBinComb parity3Fn w maj3Fn → False := by
                  intro w hw ⟨f, hf⟩
                  have h0p : ∃ x y : Fin 3 → Bool,
                      parity3Fn x = false ∧ parity3Fn y = false ∧ maj3Fn x ≠ maj3Fn y :=
                    ⟨![false, false, false], ![false, true, true], by decide, by decide, by decide⟩
                  have h1p : ∃ x y : Fin 3 → Bool,
                      parity3Fn x = true ∧ parity3Fn y = true ∧ maj3Fn x ≠ maj3Fn y :=
                    ⟨![true, false, false], ![true, true, true], by decide, by decide, by decide⟩
                  have h_two_gate : ∀ (target : (Fin 3 → Bool) → Bool),
                      ((∀ x, w x = target x) ∨ (∀ x, w x = !target x)) →
                      ∃ u' v' : (Fin 3 → Bool) → Bool,
                        (u' = g0 ∨ ∃ i : Fin 3, u' = fun x ↦ x i) ∧
                        (v' = g0 ∨ ∃ i : Fin 3, v' = fun x ↦ x i) ∧
                        IsBinComb u' v' target := by
                    intro target hwt
                    rcases hw with rfl | rfl | ⟨i, rfl⟩
                    · rcases hg1 with ⟨u', v', hu', hv', ⟨f', hf'⟩⟩
                      rcases hwt with hpos | hneg
                      · exact ⟨u', v', hu', hv', f', fun x ↦ (hpos x).symm.trans (hf' x)⟩
                      · exact ⟨u', v', hu', hv', fun r s ↦ !(f' r s),
                          fun x ↦ by dsimp only; rw [← hf' x, hneg x, Bool.not_not]⟩
                    · rcases hwt with hpos | hneg
                      · exact ⟨g0, g0, Or.inl rfl, Or.inl rfl, fun r _ ↦ r, fun x ↦ (hpos x).symm⟩
                      · exact ⟨g0, g0, Or.inl rfl, Or.inl rfl, fun r _ ↦ !r,
                          fun x ↦ by dsimp only; rw [hneg x, Bool.not_not]⟩
                    · rcases hwt with hpos | hneg
                      · exact ⟨fun x ↦ x i, fun x ↦ x i, Or.inr ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩,
                          fun r _ ↦ r, fun x ↦ (hpos x).symm⟩
                      · exact ⟨fun x ↦ x i, fun x ↦ x i, Or.inr ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩,
                          fun r _ ↦ !r, fun x ↦ by dsimp only at hneg ⊢; rw [hneg x, Bool.not_not]⟩
                  rcases eq_id_not_xor_xnor_of_nonconst_fibers hf h0p h1p with
                    hid | hnot | hpos | hneg
                  · exact not_two_gate_of_three_slices maj3_depends_all maj3_three_slices
                      hg0_indep (h_two_gate maj3Fn (Or.inl hid))
                  · exact not_two_gate_of_three_slices maj3_depends_all maj3_three_slices
                      hg0_indep (h_two_gate maj3Fn (Or.inr hnot))
                  · refine not_two_gate_of_three_slices eq3_depends_all eq3_three_slices
                      hg0_indep (h_two_gate eq3Fn (Or.inr fun x ↦ ?_))
                    rw [hpos x]
                    unfold maj3Fn parity3Fn eq3Fn Cslib.Circuits.Boolean.maj3
                    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
                  · refine not_two_gate_of_three_slices eq3_depends_all eq3_three_slices
                      hg0_indep (h_two_gate eq3Fn (Or.inl fun x ↦ ?_))
                    rw [hneg x]
                    unfold maj3Fn parity3Fn eq3Fn Cslib.Circuits.Boolean.maj3
                    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
                rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
                · rcases hcomb with ⟨f, hf⟩
                  have h1 := hf ![false, false, false]
                  have h2 := hf ![false, true, true]
                  have hp1 : parity3Fn ![false, false, false] = false := by decide
                  have hp2 : parity3Fn ![false, true, true] = false := by decide
                  rw [hp1] at h1; rw [hp2] at h2
                  exact absurd (h1.trans h2.symm) (by decide)
                · exact h_par_wire v hv' hcomb
                · exact h_par_wire u hu' (isBinComb_symm hcomb)
                · exact not_three_gate_maj3 hg0 hg1 ⟨u, v, hu', hv', hcomb⟩ rfl
              · have hsame : parity3Fn = maj3Fn := hw_low.symm.trans hmaj_g3
                exact absurd (congrFun hsame ![true, false, false]) (by decide)

private theorem program_depths_pos {g : ℕ} (p : Program (fullSignature 2 Bool) 3 g) (k : Fin g) :
    0 < p.depths k := by
  induction p with
  | empty => exact Fin.elim0 k
  | gate p' l' ih' =>
    refine Fin.lastCases ?_ ?_ k
    · rw [Program.depths_gate_last]; exact Line.depth_pos l' _
    · intro k'; rw [Program.depths_gate_castSucc]; exact ih' k'

private theorem wire_depth_le_one_isBinComb {g : ℕ} (p : Program (fullSignature 2 Bool) 3 g)
    (w : Wire 3 g) (hd : p.wireDepths w ≤ 1) :
    ∃ i j : Fin 3, IsBinComb (fun x ↦ x i) (fun x ↦ x j) (p.wireFunction fullInterpretation w) := by
  induction p with
  | empty =>
    cases w with
    | input i => exact ⟨i, i, fun a _ ↦ a, fun _ ↦ rfl⟩
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    cases w with
    | input i => exact ⟨i, i, fun a _ ↦ a, fun _ ↦ rfl⟩
    | gate j =>
      revert hd
      refine Fin.lastCases ?_ ?_ j
      · intro hd
        simp only [Program.wireDepths_gateWire, Program.depths_gate_last] at hd
        have hall0 : ∀ arg, p.wireDepths (line.wires arg) = 0 := fun arg ↦ by
          have hle := (line.depth_le_add_one_iff p.wireDepths).1 hd arg
          omega
        have hisInput : ∀ (u : Wire 3 _), p.wireDepths u = 0 →
            ∃ i : Fin 3, p.wireFunction fullInterpretation u = fun x ↦ x i := by
          intro u hu
          cases u with
          | input i => exact ⟨i, rfl⟩
          | gate k =>
            have hpos := program_depths_pos p k
            simp only [Program.wireDepths_gateWire] at hu
            omega
        rcases line with ⟨op, wires⟩
        cases op with
        | fn op =>
          obtain ⟨i, hi⟩ := hisInput (wires ⟨0, Nat.zero_lt_two⟩) (hall0 ⟨0, Nat.zero_lt_two⟩)
          obtain ⟨k, hk⟩ := hisInput (wires ⟨1, Nat.one_lt_two⟩) (hall0 ⟨1, Nat.one_lt_two⟩)
          refine ⟨i, k, fun a b ↦ op ![a, b], fun x ↦ ?_⟩
          rw [Program.wireFunction_gate]
          refine (gateFunction_gate_last_fn p op wires x).trans (congrArg op (funext fun r ↦ ?_))
          fin_cases r
          · exact congrFun hi x
          · exact congrFun hk x
        | con c =>
          refine ⟨0, 0, fun _ _ ↦ c, fun x ↦ ?_⟩
          rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
          rfl
      · intro k hd
        have hdk : p.wireDepths (.gate k) ≤ 1 := by
          simpa [Program.wireDepths_gateWire, Program.depths_gate_castSucc] using hd
        simpa [Program.wireFunction_gate, Program.gateFunction_gate_castSucc] using ih (.gate k) hdk

/-- Any 1-bit CSA circuit over `Cslib.Circuits.fullSignature 2 Bool` requires depth at least `3`
(`main.tex:389`: "requires at least three cycles to complete due to data dependencies"). -/
theorem csa_circuit_depth_ge_three (c : Circuit (fullSignature 2 Bool) 3 2)
    (hc : c.Computes fullInterpretation csaBitFn) : 3 ≤ c.depth := by
  by_contra hlt
  have hle2 : c.depth ≤ 2 := by omega
  have hw_high : c.program.wireFunction fullInterpretation (c.outputs 1) = maj3Fn := by
    funext x
    have h := congrFun (hc x) 1
    rw [circuit_eval_eq_wireFunction] at h
    simpa [csaBitFn, csaBitHigh_eq_maj3, maj3Fn] using h
  have hd_high : c.program.wireDepths (c.outputs 1) ≤ 2 := by
    have hle : c.program.wireDepths (c.outputs 1) ≤ c.depth := Circuit.outputDepths_le_depth c 1
    omega
  have hdepth2_no_maj3 : ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) 3 g) (w : Wire 3 g),
      p.wireDepths w ≤ 2 → p.wireFunction fullInterpretation w = maj3Fn → False := by
    intro g p
    induction p with
    | empty =>
      intro w _ heq
      exact program_le3_no_maj3 (by omega) .empty w heq
    | gate p line ih =>
      intro w hd heq
      cases w with
      | input i =>
        exact program_le3_no_maj3 (by omega) .empty (.input i) heq
      | gate j =>
        revert hd heq
        refine Fin.lastCases ?_ ?_ j
        · intro hd heq
          simp only [Program.wireDepths_gateWire, Program.depths_gate_last] at hd
          have hall1 : ∀ arg, p.wireDepths (line.wires arg) ≤ 1 := fun arg ↦
            (line.depth_le_add_one_iff p.wireDepths).1 hd arg
          rcases line with ⟨op, wires⟩
          cases op with
          | fn op =>
            obtain ⟨i₁, j₁, h₁⟩ :=
              wire_depth_le_one_isBinComb p (wires ⟨0, Nat.zero_lt_two⟩)
                (hall1 ⟨0, Nat.zero_lt_two⟩)
            obtain ⟨i₂, j₂, h₂⟩ :=
              wire_depth_le_one_isBinComb p (wires ⟨1, Nat.one_lt_two⟩)
                (hall1 ⟨1, Nat.one_lt_two⟩)
            have hg₂ : IsBinComb (p.wireFunction fullInterpretation (wires ⟨0, Nat.zero_lt_two⟩))
                (p.wireFunction fullInterpretation (wires ⟨1, Nat.one_lt_two⟩)) maj3Fn := by
              refine ⟨fun a b ↦ op ![a, b], fun x ↦ ?_⟩
              rw [← heq, Program.wireFunction_gate]
              exact (gateFunction_gate_last_fn p op wires x).trans
                (congrArg op (funext fun r ↦ by fin_cases r <;> rfl))
            exact not_three_gate_maj3 ⟨i₁, j₁, h₁⟩
              ⟨fun x ↦ x i₂, fun x ↦ x j₂, Or.inr ⟨i₂, rfl⟩, Or.inr ⟨j₂, rfl⟩, h₂⟩
              ⟨p.wireFunction fullInterpretation (wires ⟨0, Nat.zero_lt_two⟩),
                p.wireFunction fullInterpretation (wires ⟨1, Nat.one_lt_two⟩),
                Or.inr (Or.inl rfl), Or.inl rfl, hg₂⟩ rfl
          | con cval =>
            have hconst : ∀ x, maj3Fn x = cval := fun x ↦ by
              rw [← heq, Program.wireFunction_gate, Program.gateFunction_gate_last]
              rfl
            have h0 := hconst ![false, false, false]
            have h1 := hconst ![true, true, true]
            exact absurd (h0.trans h1.symm) (by decide)
        · intro k hd heq
          have hdk : p.wireDepths (.gate k) ≤ 2 := by
            simpa [Program.wireDepths_gateWire, Program.depths_gate_castSucc] using hd
          have heqk : p.wireFunction fullInterpretation (.gate k) = maj3Fn := by
            simpa [Program.wireFunction_gate, Program.gateFunction_gate_castSucc] using heq
          exact ih (.gate k) hdk heqk
  exact hdepth2_no_maj3 c.program (c.outputs 1) hd_high hw_high

end Papers.arxiv_1611_07612
