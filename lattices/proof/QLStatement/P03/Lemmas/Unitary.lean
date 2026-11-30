/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Unitary
public import PaperDefs.Common.Circuits

/-! TRUSTED. Fact 2.2 (Fact 19.2 of paper 2) for an arbitrary program with calls. As in Section 2.1, a quantum algorithm
is a classical one that runs circuits on fresh qubits; here these circuits measure at their end only, and no state is
kept between them. -/

public section

namespace QL

open Common Staged Crypto

namespace P03

variable (𝒢 : GateSet)

/-- The three bounds for one circuit; all gates are those of `𝒢`. The subroutine is `V₀`; steps other than calls act on
its first `a` input and `o` output qubits only, and `V` is `V₀` with the remaining qubits counted among those of the
register (in print `a = o = t₀`; with these qubits for each of at most `t₀` registers, `T = O(t₀²)`). The programs are
given `κ`, `u`, `T`, `a`, `o` and `z`. Without `V₀` the program `M'` computes a template `S` whose number of calls
satisfies `c`. From `V₀` the program `M` computes, in time quasi-linear in `poly · (1 + V₀.size)`, a circuit `D` with
`poly · (1 + |V₀|)` gates. It is `S` written out with copies of `V`, where the gates for tests and exchanges depend on
`V` only through the length `n ≤ C |V₀|` of a register (the qubits on which no gate of `V` acts are omitted); on every
input its output has the law that `S` has with copies of `V`. On the input `x` this law is `μ` whenever `H` holds of `x`
and `μ`, and `S` imitates `P` on these inputs. -/
@[expose] def Jointly (P : PolyOracleProgram) (M M' : Prog Empty Empty) (C e : ℕ) {β : Type} [Enc β] (ok : ℕ → β → Prop)
    (c : (κ u T : ℕ) → β → QuantumCircuit 𝒢.Gate → ℕ → Prop)
    (H : ∀ {α γ : Type} [Enc α] [Enc γ], (κ u T : ℕ) → β → QuantumCircuit 𝒢.Gate → α → PMF (Option γ) → Prop) : Prop :=
  ∃ (S : (Fin 5 → ℕ) × β → Template 𝒢.Gate)
    (Z : ∀ i, ℕ → Template.Step (S i).qubits (S i).registerCount 𝒢.Gate → List (𝒢.Gate × List ℕ)),
    FPBy M' C (fun i : (Fin 5 → ℕ) × β => (fun k => unary (i.1 k), i.2)) S ∧
    ∀ κ u T a o z (V₀ : QuantumCircuit 𝒢.Gate), V₀.WellFormed → a + o ≤ T → ok T z → let i := (![κ, u, T, a, o], z)
      let V := V₀.resize a o
      let N : ℕ := (κ + u + T + 2) ^ C * (V₀.size + 1) * (V₀.size.log2 + 2) ^ C
      c κ u T z V (S i).calls ∧ (S i).size ≤ (κ + u + T + 2) ^ e ∧
      DeterministicTime M (unary κ, unary u, unary T, z, unary a, unary o, V₀) N fun D : QuantumCircuit 𝒢.Gate =>
        D.WellFormed ∧ D.Unitary ∧ D.inputQubits = 64 * κ ∧
          D.gates.length ≤ (κ + u + T + 2) ^ e * (1 + V₀.gates.length) ∧
        (∃ n ≤ C * V₀.gates.length, Copied (S i) V D (Z i n)) ∧ (S i).Implements V D.law ∧
        (Imitates V (S i) P κ u fun x => ∃ (γ : Type) (_ : Enc γ) (μ : PMF (Option γ)), H κ u T z V x μ) ∧
        ∀ (α γ : Type) [Enc α] [Enc γ] (x : α), (bitsOf x).length ≤ 64 * κ → ∀ μ : PMF (Option γ), H κ u T z V x μ →
          ∀ y, spells (D.law fun k => (bitsOf x).getD k false) y = μ (some y)

variable {𝒢} in
/-- `P` makes calls to a subroutine that `V` implements on the inputs of the runs, and its output has the law `μ`. -/
@[expose] def CallsTo {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u T : ℕ) (V : QuantumCircuit 𝒢.Gate) (x : α)
    (μ : PMF (Option γ)) : Prop :=
  ∃ dom sub, (∀ y, dom y → V.law y = sub y) ∧ Calling V dom sub P u x T (· = μ)

/-- Nothing is assumed; holds for every standard set of gates. P03 Fact 2.2; P02 Fact 19.2, without the last
sentence. -/
@[expose] def Composition (P : PolyOracleProgram) (M M' : Prog Empty Empty) (C e : ℕ) : Prop :=
  Jointly 𝒢 P (β := Unit) M M' C e ⊤ ⊤ fun _ u T _ V x μ => CallsTo P u T V x μ

/-- Nothing is assumed; holds for every standard set of gates. P03 Fact 2.2; P02 Fact 19.2, with the last sentence, for
an algorithm `P` whose inputs are the strings in `dom`: if the calls and their directions are the same for all outcomes,
in all runs on inputs of at most `64 κ` bits, there is one copy for each call. -/
@[expose] def FixedComposition (P : PolyOracleProgram) (dom : BinaryTree → Prop) (M M' : Prog Empty Empty)
    (C e : ℕ) : Prop :=
  let input (κ : ℕ) (x : BinaryTree) := dom x ∧ (bitsOf x).length ≤ 64 * κ
  let fixed (κ u T : ℕ) (V : QuantumCircuit 𝒢.Gate) (p : List Bool) :=
    ∀ x, input κ x → FixedCalls 𝒢.Gate P u x V.inputQubits V.outputQubits T p
  Jointly 𝒢 P (β := Unit) M M' C e ⊤ (fun κ u T _ V n => ∀ p, (∃ x, input κ x) → fixed κ u T V p → n = p.length)
    fun κ u T _ V x μ => input κ (enc x) ∧ CallsTo P u T V x μ ∧ ∃ p, fixed κ u T V p

/-- Nothing is assumed; holds for every standard set of gates. P03 Fact 2.2; P02 Fact 19.2, the last sentence if only
the runs that occur with `V` are known to make the same calls: the programs are also given the list `p` of their
directions. -/
@[expose] def ListedComposition (P : PolyOracleProgram) (M M' : Prog Empty Empty) (C e : ℕ) : Prop :=
  Jointly 𝒢 P (β := List Bool) M M' C e (fun T p => p.length ≤ T) (fun _ _ _ p _ n => n = p.length)
    fun _ u T p V x μ => CallsTo P u T V x μ ∧
      P.Asks u x (serving V ⊤ V.law) fun l => l.reverse.flatMap Request.directions = p

/-- Nothing is assumed; holds for every standard set of gates. The variant in the first step of the proof of Lemma
18.8: if `P` makes at most `Q ≤ T` calls in every run, there are `2 Q` copies. The programs are also given `Q` in
unary. -/
@[expose] def Together (P : PolyOracleProgram) (M M' : Prog Empty Empty) (C e : ℕ) : Prop :=
  Jointly 𝒢 P (β := List Unit) M M' C e (fun T q => q.length ≤ T) (fun _ _ _ q _ n => n = 2 * q.length)
    fun _ u T q V x μ => CallsTo P u T V x μ ∧
      P.Spends u x (serving V ⊤ V.law) (·.directions.length) q.length

end P03

end QL
