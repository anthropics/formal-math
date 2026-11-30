/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.ProgramCode
public import PaperDefs.P01.Notions
public import PaperDetails.Common.Listed
public import PaperDetails.Common.Hiding
public import Mathlib.Algebra.Field.ZMod
public import PaperDetails.Common.Tree

/-! # Paper 1: the law of the output of a program; uniform circuits -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real

/-- On the string of `x`, filled up with zeros to whole words, `P` halts, always with an output, and the sets of outputs
have the probabilities `law`. -/
def HasOutputLaw {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (x : α) (law : Set β → ℝ) : Prop :=
  let input := wordsOf x
  law .univ = 1 ∧ ∃ T m : ℕ, HaltsOn P [input.length] input T ∧
    law = fun S => outputWeight P [input.length] T input fun r : BitVec m => ∃ y ∈ S, Says r y

/-! ## Uniform circuits

Theorems on circuits hold for every set of gates as in Definition A.8 (`GateSet.Elementary`). The size in Definition
A.8 is the number of operations; `QuantumCircuit.size` also counts the qubits. `poly(β)` is `(β + 2)^C`, and
`UnaryNumber.mk n` is the number `n` in unary. -/

section

open Common

variable {G : Type} [Gates G]

/-- The probability that the output register begins with a string in `S`, if the input register begins with `x`. -/
noncomputable def circuitProbability [Gates.Matrices G] (𝒞 : QuantumCircuit G) (x : List Bool) (S : Set (List Bool)) :
    ℝ :=
  (𝒞.law (x.getD · false)).prob {y | ∃ s ∈ S, s <+: .ofFn y}

/-- The string `s` holds the list `l` in `n` entries of `κ` bits: empty entries first, then for each member a one and
its string; entries are filled up with zeros. -/
def HoldsList {Y : Type} [Enc Y] (n κ : ℕ) (l : List Y) (s : List Bool) : Prop :=
  l.length ≤ n ∧ (∀ y ∈ l, (bitsOf y).length < κ) ∧
    s = (List.replicate (n - l.length) [] ++ l.map (true :: bitsOf ·)).flatMap (List.takeD κ · false)

/-- From the parameters `p` the program `P` lists, in `T` steps an operation, one circuit over `𝒢` of the given size and
space whose output register has `n` entries; on each input `x` the probabilities of the sets of lists that it returns
satisfy `Φ x`. Nothing is asked of parameters for which there is no input. -/
def ReturnsList {α X Y : Type} [Enc α] [Enc X] [Enc Y] (𝒢 : GateSet) (P : Prog Empty Empty) (p : α) (T size space : ℝ)
    (n : ℕ) (Φ : X → (Set (List Y) → ℝ) → Prop) : Prop :=
  Nonempty X → ∃ (𝒞 : QuantumCircuit 𝒢.Gate) (κ : ℕ), 𝒞.WellFormed ∧ 𝒞.IsUniform P p T ∧ 𝒞.size ≤ size ∧
    𝒞.SpaceAtMost space ∧ 𝒞.outputQubits = n * κ ∧ ∀ x, (bitsOf x).length ≤ 𝒞.inputQubits ∧
      Φ x fun S => circuitProbability 𝒞 (bitsOf x) {s | ∃ l ∈ S, HoldsList n κ l s}

/-- A description of a program is a table of lists of instructions, written as numbers, and the number of the list with
which the program begins. -/
def IsDescriptionOf (d : ProgramTable.Table × ℕ) (P : Prog Empty Empty) : Prop :=
  ProgramTable.DescribesAt d.1 nofun P d.2

/-- `d` describes a deterministic program that computes `f i` from `x i` in time `T`. -/
def Describes {ι α β : Type} [Enc α] [Enc β] (d : ProgramTable.Table × ℕ) (T : ℕ) (x : ι → α) (f : ι → β) : Prop :=
  ∃ P S, IsDescriptionOf d P ∧ ∀ i, DeterministicTime P (x i) T (space := S) (· = f i)

/-- The circuits that Theorems 4.11, 32.16 and 37.13 are given: `Prep`, on a register of qubits, and the circuit for the
controlled action of a group on this register, with ancillas. Both read further objects from the data qubits; the
second also reads a group element, as a string of `n` bits. -/
structure GivenCircuits (n : ℕ) (G : Type) [Gates G] : Type where
  (dataQubits registerQubits ancillaQubits : ℕ)
  prepGates : List (Placed (dataQubits + registerQubits + 0) G)
  actGates : List (Placed (dataQubits + n + registerQubits + ancillaQubits) G)

namespace GivenCircuits

variable {n : ℕ} (D : GivenCircuits n G)

/-- `Prep` -/
abbrev prep : QuantumCircuit G := ⟨D.dataQubits, D.registerQubits, 0, D.prepGates.map .inl⟩

/-- The circuit for the controlled action. -/
abbrev action : QuantumCircuit G := ⟨D.dataQubits + n, D.registerQubits, D.ancillaQubits, D.actGates.map .inl⟩

instance [Enc G] : Enc (GivenCircuits n G) := ⟨fun D => enc (D.prep, D.action)⟩

variable [Gates.Matrices G] (x : Fin D.dataQubits → Bool)

/-- The state `Prep |0⟩`, with `x` as further objects. -/
noncomputable def state (y : Fin D.registerQubits → Bool) : ℂ :=
  circuitOperator D.prepGates (D.prep.join (.ofFn x) (.ofFn y) 0) (D.prep.join (.ofFn x) [] 0)

/-- The second circuit applies `U g` to the register when it reads `code g`; its ancillas begin and end in `|0⟩`. -/
def Applies {Γ : Type} (code : Γ → Fin n → Bool)
    (U : Γ → Matrix (Fin D.registerQubits → Bool) (Fin D.registerQubits → Bool) ℂ) : Prop :=
  ∀ g y z y', circuitOperator D.actGates (D.action.join (.ofFn (Fin.append x (code g))) (.ofFn y) z)
    (D.action.join (.ofFn (Fin.append x (code g))) (.ofFn y') 0) = if z = 0 then U g y y' else 0

/-- The second circuit applies the representation `U`, and `Prep |0⟩` is within `ε₁` of a state that hides `H`. -/
def Hide {Γ : Type} [Group Γ] (code : Γ → Fin n → Bool) (U : Sieve.Representation Γ (Fin D.registerQubits → Bool))
    (H : Subgroup Γ) (ε₁ : ℝ) : Prop :=
  D.Applies x code U.act ∧ ∃ Ψ, Sieve.Hides U H Ψ ∧ stateDistance (D.state x) Ψ ≤ ε₁

end GivenCircuits

end

end QL.P01
