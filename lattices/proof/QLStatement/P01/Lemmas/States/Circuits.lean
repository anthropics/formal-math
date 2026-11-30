/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Recovery
public import QLStatement.P01.Lemmas.States.PartOne
public import QLStatement.P01.Text.Five.Four

/-! TRUSTED. Part 5 of paper 1: the unitary circuits of Lemmas 32.2, 34.2, 37.10 and Theorem 34.3. A program `P` that
is given the parameters writes ONE circuit over the gates `𝒢`, which carries out the printed circuit on every input. -/

public section

namespace QL.Iso

open Crypto Matrix Real Staged Common Pair Four
open scoped BigOperators Pointwise
open F2 (V)

variable (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

open Classical in
/-- Lemma 32.2, for `m ≤ w` equations. -/
@[expose] def SolutionsCircuit : Prop :=
  ∀ m w : ℕ, m ≤ w →
    let U (x : Matrix (Fin m) (Fin w) (ZMod 2) × V m) := map (fun _ : Unit => 0) ⨾ Stab.solve x.1 x.2
    Builds 𝒢 P (UnaryNumber.mk m, UnaryNumber.mk w) ((w + 2) ^ C) U ∧
    ∀ A b, (∃ y, A *ᵥ y = b) → ∀ y,
      (U (A, b)).mat y () = if A *ᵥ y = b then ((√(Nat.card {y // A *ᵥ y = b}) : ℝ) : ℂ)⁻¹ else 0

open Classical in
/-- Lemma 37.10. The registers are those of `y`, of the further qubits and of the flag qubit. In (b) `μ` is the law of
`(l₀, f₀)`. -/
@[expose] def SystemCircuit : Prop :=
  ∀ n n' n'' d : ℕ, 1 ≤ d → n' + n'' + (n'' + 1) * (n'' + d) ≤ n →
    let U (s : System n n' n'') := map (fun _ : Unit => 0) ⨾ s.circuit True d
    Builds 𝒢 P (UnaryNumber.mk n, UnaryNumber.mk n', UnaryNumber.mk n'', UnaryNumber.mk d) ((n + 2) ^ C) U ∧
    ∃ r : System n n' n'' → V n → ℝ,
      (∀ s y z, (U s).mat (y, z, 0) () = if z = 0 then (√(r s y) : ℂ) else 0) ∧
      (∀ s y, if s.L *ᵥ y = s.l₀ ∧ s.f y = 0 then r s y ∈ Set.Icc 0 (2 ^ ((n' + 2 * n'' : ℤ) - n)) else r s y = 0) ∧
      ∀ μ : PMF (V n' × (Fin n'' → ZMod 4)), (μ.expectation fun p => 𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4),
        (1 - ∑ y, r ⟨.of fun k t => (c t).1 k, p.1, fun t => (c t).2, p.2⟩ y)) ≤ 2 * (2 ^ d : ℝ)⁻¹

variable [Means]

/-- Lemma 34.2; the inputs are those of Lemma A.11. States are compared up to a global phase (Convention A.9). -/
@[expose] def GaussianCircuit : Prop :=
  ∀ (m β : ℕ) (aSq ε : ℚ), 1 ≤ m → 0 < ε → ε ≤ 1 / 2 → 0 < aSq → exp (-π * aSq) ≤ 1 / (24 * m) →
    let K := kleinBits β
    let U (x : KleinInput m β aSq ε) :=
      map (fun _ : Unit => 0) ⨾ fineSuperposition aSq ε K (fineReg m aSq ε K) x.G x.sSq
    Builds 𝒢 P (UnaryNumber.mk m, UnaryNumber.mk β, ε, aSq) ((β + ⌈aSq⌉₊ + 2) ^ C) U ∧
    ∀ x : KleinInput m β aSq ε, let D : PMF (Fin m → ℤ) := gaussianLaw fun z => (quad x.G (z ·) / x.sSq : ℚ)
      ∃ c : ℂ, ‖c‖ = 1 ∧
        StateNear (Prod.map Regev.Words.val id) ((U x).mat · ()) (besideZero fun z => c * √(D.real z)) ε

/-- The inputs of Theorem 34.3: the Gram matrix of a basis of `L`, a basis `B` of `M`, `Ω`, `(v_i)` and `(v'_i)`. -/
structure CopyData (r β : ℕ) (R₁Sq : ℚ) : Type where
  G : Matrix (Fin r) (Fin r) ℚ
  B : Fin r → Fin r → ℚ
  Ω : EndStr (Fin r)
  v : Fin r → Fin r → ℚ
  v' : Fin r → Fin r → ℚ
  posDef : G.PosDef
  indep : LinearIndependent ℚ B
  le : .span ℤ (Set.range B) ≤ (4 : ℤ) • ℤ^r
  valid : Ω.Valid
  frame : Pair.IsFrame G (integerVectors _) v R₁Sq
  frame' : ∃ RM ≥ (0 : ℝ), Pair.IsFrame G (sharp G (.span ℤ (Set.range B))) v' (RM ^ 2) ∧ 8 * √R₁Sq * RM ≤ 1
  bits : leafCount (G, B, Ω, v, v') ≤ β

namespace CopyData

variable {r β : ℕ} {R₁Sq : ℚ} (x : CopyData r β R₁Sq)

noncomputable instance : Enc (CopyData r β R₁Sq) := ⟨fun x => enc (x.G, x.B, x.Ω, x.v, x.v')⟩

/-- The input in the coordinates of the given basis of `L`. -/
@[expose] def input : Input (Fin r) r :=
  ⟨x.G, integerVectors _, .span ℤ (Set.range x.B), x.Ω, x.v, x.v', (Pi.single · 1), x.B⟩

open Classical in
/-- `Θ`, with the classes encoded as in Definition 34.1. -/
@[expose] noncomputable def classVector (ν : ℕ) (s sStar : ℝ) : Option (Str r ν) → ℂ :=
  classState x.G x.Ω s sStar (quot x.input.L x.input.M) fun l =>
    some (fun i => encode x.G x.input.e (planes x.G x.input.e') (l.cls i).out, l.gram, l.grams, l.hnf)

end CopyData

noncomputable instance {r β ν aSq ε} : Enc (CopyReg r β ν aSq ε) := inferInstance

/-- Theorem 34.3; the registers of the circuit are laid out for data of `β'` bits. The program is not told the type of
`Ω`. -/
@[expose] def CopyCircuit [Sines] : Prop :=
  ∀ (r β d ν : ℕ) (ε aSq R₁Sq : ℚ), 1 ≤ r → 9 ≤ d → 0 < aSq → 0 < ε → ε ≤ 1 / 2 → leafCount ε ≤ β → leafCount aSq ≤ β →
    leafCount R₁Sq ≤ β → 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq →
      8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν →
    ∃ β' ≤ (β + ν + 2) ^ C, let U (x : CopyData r β R₁Sq) := x.input.prep β' d ν aSq R₁Sq ε
      Builds 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β, UnaryNumber.mk ν, d, ε, aSq, R₁Sq) ((β + ν + 2) ^ C) U ∧
      ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ StateNear id ((U x).mat · ())
        (besideZero (c • x.classVector ν √(aSq * R₁Sq) √(aSq * R₁Sq * (r + 2 * d) / 3)))
        (√(8 * r * ν * exp (-d)) + ε)

end QL.Iso
