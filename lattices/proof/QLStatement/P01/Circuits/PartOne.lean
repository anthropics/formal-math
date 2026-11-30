/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.P01.Circuits.Input
public import QLStatement.P01.Circuits.SortedLists
public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.P01.Text.One.Inputs

/-! TRUSTED. Part 1 of paper 1: the uniform circuits of Theorem 5.2, Corollary 5.3 and Proposition 6.3 (a program `P`
that is given the parameters writes ONE circuit, which carries out the printed circuit on every input), and the unitary
circuit of Proposition 7.3. The circuits are over a set `𝒢` of gates as in Definition A.8, on which `P` depends.
Nothing is assumed. -/

public section

namespace QL.IntLat

open Crypto Matrix Sieve F2 Decoder

/-- Definition A.8, uniform circuits. The parameters are the rank `r`, the bound `β` (both in unary) and `p`. From them
`P` computes, in `(β + 2)^C` steps each, the operations of a circuit over `𝒢` of size at most `T` that carries out `R x`
for every input `x`, with its measurements, and writes `output`; the length of the output register, which `P` computes
first, lies in `lengths`. The statements bound the bits of `p` and `x` by `β`. Nothing is asked of parameters for which
there is no input. -/
@[expose]
def Uniform {α X Y : Type} [Enc α] [Enc X] [Enc Y] (𝒢 : GateSet) (P : Prog Empty Empty) (C r β : ℕ) (p : α) (T : ℝ)
    (R : X → Trial Y) (output : Y → List Bool := bitsOf) (lengths : Set ℕ := .univ) : Prop :=
  Nonempty X → ∃ 𝒞 : Common.QuantumCircuit 𝒢.Gate, 𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk β, p) ((β + 2) ^ C) ∧
    𝒞.outputQubits ∈ lengths ∧ 𝒞.size ≤ T ∧ 𝒞.CarriesOut bitsOf R fun _ => output

section
variable {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ) (l : List (Submodule ℤ (Fin r → ℤ)))

/-- A sorted list of pairwise orthogonal nonzero unimodular summands. -/
structure IsUnitList : Prop extends SortedEntries κ l where
  orthogonal : l.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV u) (ratV v) = 0
  summand : ∀ P ∈ l, P ≠ ⊥ ∧ IsUnimodularSummand G P

end

variable [Means] [Elimination] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- Theorem 5.2. The output register holds the list in `r` entries, whose length does not depend on the input: an
integer has `κ = (β + 2)^e` words (this is not the `κ` of Table 5.1). -/
@[expose] def UnitsCircuit : Prop := ∃ e ≤ C,
  ∀ (r β : ℕ) (R : ℚ), 1 ≤ r → r ≤ β → 2 ≤ R → leafCount R ≤ β → let κ := (β + 2) ^ e
    Uniform 𝒢 P C r β R (parN r R * (β + 2) ^ C) (fun x : UnitsData r β R => (unitsTrial β R x.G x.W).map (entries κ)) ∧
    ∀ x : UnitsData r β R, ∃ μ, (unitsTrial β R x.G x.W).HasLaw μ ∧ (∀ l ∈ μ.support, IsUnitList x.G κ l) ∧
      3 / 4 ≤ μ.prob {l | IsFullList x.G l}

/-- Corollary 5.3; the bits of `ε` count in `β`, and an integer has `κ = (β + 2)^e` words. -/
@[expose] def AmplifyCircuit : Prop := ∃ e ≤ C,
  ∀ (r β : ℕ) (R ε : ℚ), 1 ≤ r → r ≤ β → 2 ≤ R → 0 < ε → ε < 1 → leafCount (R, ε) ≤ β → let κ := (β + 2) ^ e
    Uniform 𝒢 P C r β (R, ε) (parN r R * (β + 2) ^ C)
      (fun x : UnitsData r β R => (amplifyTrial β R ε x.G x.W).map (entries κ)) ∧
    ∀ x : UnitsData r β R, ∃ μ, (amplifyTrial β R ε x.G x.W).HasLaw μ ∧ (∀ l ∈ μ.support, IsUnitList x.G κ l) ∧
      1 - (ε : ℝ) ≤ μ.prob {l | IsFullList x.G l}

/-- Proposition 6.3. -/
@[expose] def DecoderCircuit : Prop :=
  ∀ (m β : ℕ) (ε : ℚ), 1 ≤ m → m ≤ β → 0 < ε → ε ≤ 1 / 2 → leafCount ε ≤ β →
    Uniform 𝒢 P C m β ε (parN (m + 1) (145 * m ^ 2) * (β + 2) ^ C)
      (fun x : DecoderData m β => decoderTrial β ε x.G x.W x.t) ∧
    ∀ x : DecoderData m β,
      let Z : Set (Fin m → ℚ) := {z | IsError x.G x.t z}
      ∃ μ, (decoderTrial β ε x.G x.W x.t).HasLaw μ ∧ (∀ z, some z ∈ μ.support → z ∈ Z) ∧ Z.Subsingleton ∧
        ∀ z ∈ Z, 1 - (ε : ℝ) ≤ μ.prob {some z}

omit [Elimination] in
/-- For every `x`, with `input x` written by the NOT gates, the circuit of `F` carries out Construction B.1 for `s x`
with a unitary form of the circuit `R x`, which reads `v x`. At the end the low qubits hold `y`, `k` words an entry.
All that was computed on the way has been uncomputed: once the input is erased, the qubits hold a word `rest` that the
contents of the registers determine, and they are zero outside `y` if the other registers are as at the start. -/
@[expose] def _root_.QL.InputCircuit.CarriesSteps {𝒢 : GateSet} {k m : ℕ} (F : InputCircuit (wordBits * k * m) 𝒢.Gate)
    {X : Type} (input : X → List Bool) (s : X → Regev.Step) {A : X → Type} [∀ x, Enc (A x)] (v : ∀ x, A x)
    (R : ∀ x, (s x).OnCosets) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (V : ∀ _, _ → Staged W W) (z : W) (out : ∀ _, _ → W → _) (final : _)
    (rest : BinaryTree → W → BitVec F.qubits),
    PurifiesOn V z out R ∧ F.CarriesOut input (fun x => Regev.regevOn (s x) (V x) z (out x) (v x)) final ∧
    ∀ x t (u : BitVec F.a) (y : BitVec (wordBits * k * m)), final ⟨x, t⟩ = some (u ++ y) →
      List.ofFn (registerValue y) = .ofFn t.1.2.val ∧ (u ++ y) ^^^ F.start (input x) = rest (enc t.1) t.2 ∧
        (t.1.1 = 0 → t.2 = z → rest (enc t.1) t.2 = 0#F.a ++ y)

/-- For all values of the parameters `m`, `β`, `ε` and further ones in `E`, a circuit whose low qubits are the register
of `y`. An integer `⟨y, e_i⟩` has as many words as it has bits in Construction B.1, with the registers `s m β ε`. -/
abbrev SamplerFamily (E : Type) (s : ℕ → ℕ → ℚ → Regev.Size) : Type :=
  ∀ (m β : ℕ) (p : E × ℚ), InputCircuit (wordBits * (s m β p.2).outWidth * (s m β p.2).m) 𝒢.Gate

omit [Elimination] in
/-- The unitary circuit of Proposition 7.3 with the decoders `R`, and its state. From the parameters and the data `q`
the program writes the number of further qubits and the gates: NOT gates that write these, the circuit of `F` for the
parameters, and the same NOT gates; there are at most `T` gates and `T` qubits. The circuit of `F` serves all data with
the property `ok` and is uniform: `P'` lists it. -/
@[expose] def WritesSampler (P' : Prog Empty Empty) {E : Type} [Enc E] (F : SamplerFamily 𝒢 E Sampler.drawSize)
    (ok : Sampler.Draw → Prop) (R : ∀ (q : Sampler.Draw) β, (q.step β).OnCosets) (q : Sampler.Draw) (β : ℕ) (e : E)
    (T : ℝ) : Prop :=
  let p := (UnaryNumber.mk q.m, UnaryNumber.mk β, e, q.ε)
  let 𝒞 := F q.m β (e, q.ε)
  let U := 𝒞.gates (bitsOf (p, q.data))
  let draw (d : Sampler.Draw.Inputs ok q.m β q.ε) := Sampler.Draw.of q.ε d.1
  DeterministicTime P (p, q.data) T (· = (𝒞.a, U)) ∧ U.length ≤ T ∧ 𝒞.qubits ≤ T ∧
    𝒞.CarriesSteps (fun d => bitsOf (p, (draw d).data)) (fun d => (draw d).step β) (fun d => ((draw d).G, (draw d).X))
      (fun d => R (draw d) β) ∧
    Prepares U (fun y => drawProb q {y}) q.ε ∧ 𝒞.IsUniform P' p ((β + 2) ^ C)

/-- Proposition 7.3, the unitary circuit and the state. -/
@[expose] def SamplesCircuit (P' : Prog Empty Empty) : Prop :=
  ∃ F, ∀ (q : Sampler.Draw) β, 1 ≤ q.m → IsDraw q → leafCount q ≤ β →
    WritesSampler 𝒢 P C P' F IsDraw (·.decoding) q β () (parN (q.m + 1) (145 * q.m ^ 2) * (β + 2) ^ C)

end QL.IntLat
