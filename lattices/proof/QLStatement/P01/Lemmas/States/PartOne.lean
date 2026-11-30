/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Residues
public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Tie.Circuit.Quick
public import QLStatement.Base.Routines.Klein
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperDetails.Common.DiscreteGaussian

/-! TRUSTED. Paper 1, Appendix A: the unitary circuits of Fact A.10 (b) and Lemma A.11. A program `P` that is given the
parameters writes ONE circuit over a set `𝒢` of gates as in Definition A.8, which applies the printed circuit for every
content of its input register. -/

public section

namespace QL

open Crypto Matrix Real Staged Common ByBits Regev

/-- The inputs of Lemma A.11: the Gram matrix and `s²`; `wide` is `s ≥ a ‖ẽ_i‖`. -/
structure KleinInput (m β : ℕ) (aSq ε : ℚ) : Type where
  G : Matrix (Fin m) (Fin m) ℚ
  sSq : ℚ
  posDef : G.PosDef
  wide : ∀ i, aSq * gsSq G i ≤ sSq
  bits : leafCount (G, aSq, sSq, ε) ≤ β

instance {m β : ℕ} {aSq ε : ℚ} : Enc (KleinInput m β aSq ε) := ⟨fun x => enc (x.G, x.sSq)⟩

variable [Means] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- The contents of a qubit and of the ancilla. -/
@[expose] def twoQubits (x : ZMod 2 × Spare) : List Bool := [x.1 = 1, x.2 0 = 1]

/-- The number `⌈lg (1 / ε)⌉`, which a program is given in place of `ε`. -/
@[expose] noncomputable def errorBits (ε : ℝ) : ℕ := ⌈logb 2 (1 / ε)⌉₊

/-- Fact A.10 (b), the rotation of a qubit; the input register contains `k`. Here and for the phase shifts below,
`Means.Quick` bounds the words for the `j` factors as the proof does. -/
@[expose] def RotationCircuit : Prop := Means.Quick ∧
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → let e := errorBits ε
    BuildsOn 𝒢 P (UnaryNumber.mk j, UnaryNumber.mk e) ((j + e + 2) ^ C) (rotateBy e j) (fun _ => twoQubits)
      (fun _ => twoQubits) ∧ ∀ k : Bits j, let θ := 2 * π * k.val / 2 ^ j
      Approximates (rotateBy e j k).mat (Ket.rot (cos θ) (sin θ)) ε

/-- Fact A.10 (b), the phase shift that is applied to the state `|1⟩` of a qubit. -/
@[expose] def PhaseCircuit : Prop := Means.Quick ∧
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → let e := errorBits ε
    let U (k : Bits j) : Staged (ZMod 2 × Spare) (ZMod 2 × Spare) := onSnd (shiftBy e j k)
    BuildsOn 𝒢 P (UnaryNumber.mk j, UnaryNumber.mk e) ((j + e + 2) ^ C) U (fun _ => twoQubits) (fun _ => twoQubits) ∧
    ∀ k : Bits j, let θ := 2 * π * k.val / 2 ^ j
      Approximates (U k).mat (diagonal fun c => if c = 1 then Complex.exp (θ * .I) else 1) ε

/-- Fact A.10 (b), the phase shift `|k⟩ ↦ exp(2πi k / 2^j) |k⟩`; the circuit acts on the ancilla alone. -/
@[expose] def ShiftCircuit : Prop := Means.Quick ∧
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → let e := errorBits ε
    let U (k : Bits j) : Staged (Unit × Spare) (Unit × Spare) := onSnd fun _ => shiftBy e j k 1
    BuildsOn 𝒢 P (UnaryNumber.mk j, UnaryNumber.mk e) ((j + e + 2) ^ C) U (fun _ x => [x.2 0 = 1])
      (fun _ x => [x.2 0 = 1]) ∧ ∀ k : Bits j, let θ := 2 * π * k.val / 2 ^ j
      Approximates (U k).mat (diagonal fun _ => Complex.exp (θ * .I)) ε

/-- Lemma A.11, in the coordinates of the basis (`Part1.superposition_lattice` reads it on a lattice). The bits of `ε`
count in `β`, so that `log (1 / ε) ≤ β`. -/
@[expose] def SuperpositionCircuit : Prop :=
  ∀ (m β : ℕ) (aSq ε : ℚ), 1 ≤ m → 0 < ε → ε ≤ 1 / 2 → 0 < aSq → exp (-π * aSq) ≤ 1 / (24 * m) →
    let K := kleinBits β
    let U (x : KleinInput m β aSq ε) := map (fun _ : Unit => 0) ⨾ superposition aSq ε K (kleinReg m aSq ε K) x.G x.sSq
    Builds 𝒢 P (UnaryNumber.mk m, UnaryNumber.mk β, ε, aSq) ((β + ⌈aSq⌉₊ + 2) ^ C) U ∧
    ∀ x : KleinInput m β aSq ε, let D : PMF (Fin m → ℤ) := gaussianLaw fun z => (quad x.G (z ·) / x.sSq : ℚ)
      StateNear (Prod.map Words.val id) ((U x).mat · ()) (besideZero fun z => √(D.real z)) (5 * m * exp (-π * aSq) + ε)

end QL
