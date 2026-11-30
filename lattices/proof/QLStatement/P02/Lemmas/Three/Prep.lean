/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.P02.Text.Three.Grid

/-! TRUSTED. Paper 2, Lemma B.1: Gaussian states. The points of `𝔾` are given by their coefficients. -/

public section

namespace QL.P02

open Crypto Common Matrix Real Staged Prep

/-- The gates that Appendix B.1 allows first: the Hadamard, NOT, controlled-NOT and Toffoli gates; the controlled
rotation or (`shift`) the controlled phase shift with the number `d`, or its inverse. -/
@[expose] def TurnGate : Type := {g : Crypto.Gate // g ≠ .s ∧ g ≠ .t} ⊕ (Bool × Bool × ℕ)

namespace TurnGate

instance : Enc TurnGate := inferInstanceAs (Enc (_ ⊕ _))

instance : Gates TurnGate where
  arity := Sum.elim (Gates.arity ·.1) fun _ => 2
  control
    | .inl g, j => Gates.control g.1 j
    | .inr _, j => j.1 = 0

/-- The contents of two qubits. -/
@[expose] def two (x : BitVec 2) : Two := (if x[0] then 1 else 0, if x[1] then 1 else 0)

noncomputable instance : Gates.Matrices TurnGate where
  mat
    | .inl g => g.1.mat
    | .inr (shift, inverse, d) =>
      let U := bif shift then ctlShift d else ctlRot d
      (bif inverse then Uᴴ else U).submatrix two two

end TurnGate

/-- The data of Lemma B.1, with the conventions of Section 19.2: `B` is a basis of `X`, `R = 2^l` and `τ² = sq`. -/
structure PrepInput : Type where
  (d n l p : ℕ)
  B : List (QVec d)
  sq : ℚ
  indep : Indep B
  rank : 1 ≤ B.length ∧ B.length ≤ n
  large : 8 ≤ n
  even : 1 ≤ l
  pos : 0 < sq
  wide : ∀ b ∈ dualL B, √n * ‖toSpace b‖ ≤ √sq * 2 ^ l
  precision : 1 ≤ p

/-- What a program is given. -/
abbrev PrepInput.told (x : PrepInput) : List Unit × List Unit × List Unit × List (QVec x.d) × ℚ :=
  (unary x.n, unary x.p, unary x.l, x.B, x.sq)

/-- `φ` is a finitely supported unit vector of `ℓ₂(𝔾)` within `e^(-n) + 2^(-p)` of `ψ = D_(𝔾, τ)^(1/2)`. -/
structure PrepInput.Near (x : PrepInput) (φ : Coefficients x.B.length → ℂ) : Prop where
  finite : φ.support.Finite
  unit : ∑' y, ‖φ y‖ ^ 2 = 1
  near : let D : PMF (Coefficients x.B.length) := gaussianLaw fun y => normSq (gptQ x.B x.l y) / x.sq
    √(∑' y, ‖φ y - √(D.real y)‖ ^ 2) ≤ exp (-x.n) + 2⁻¹ ^ x.p

/-- In time polynomial in `n`, `p`, `log R` and the size of `(B, τ²)` the program `M` computes a circuit over `G` that
carries out the printed circuit on fresh qubits, with the operators for the rotations within `2^(-e)`. Its state is
within `ε` of `z φ ⊗ |0⟩`, for a vector `φ` as in the lemma and a phase `z ∈ Z`. -/
@[expose] def WritesState (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Means] [Series] [Turns]
    (M : Prog Empty Empty) (C : ℕ) (e : PrepInput → ℕ) (ε : PrepInput → ℝ) (Z : Set ℂ) : Prop :=
  ∃ (D : PrepInput → QuantumCircuit G) (w : PrepInput → ℕ), FPBy M C PrepInput.told D ∧ ∀ x,
    let U := map (fun _ : Unit => 0) ⨾ gaussianState x.B x.n x.l x.sq (w x) x.p (e x)
    (D x).AppliesOn (fun _ : Unit => []) (fun _ => U) (fun _ _ => []) (fun _ => Enc.bitsOf) ∧
      ∃ φ, x.Near φ ∧ ∃ z ∈ Z, StateNear (Prod.map QS.centeredCoset id) (U.mat · ()) (besideZero (z • φ)) (ε x)

/-- P02 Lemma B.1; nothing is assumed. The circuit has controlled rotations, and its state is `φ ⊗ |0⟩`. -/
@[expose] def GaussianStates (M : Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ (_ : Means) (_ : Series) (_ : Turns), Turns.Exact ∧ WritesState TurnGate M C 0 0 {1}

/-- P02 Appendix B.1, «The finite-precision version of QSample»: the circuit of Lemma B.1 over a set of gates as in
Section 19.1; nothing is assumed. Each rotation is approximated up to a global phase within `2^(-p)` divided by the
number of rotations and phase shifts. For `p = 2 n` this is the state from which that version starts. -/
@[expose] def GaussianStatesOver (𝒢 : GateSet) (M : Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ (_ : Means) (_ : Series) (_ : Turns), WritesState 𝒢.Gate M C
    (fun x => x.p + Nat.clog 2 (turnCount x.B x.n x.l x.sq x.p)) (fun x => 2⁻¹ ^ x.p) {z | ‖z‖ = 1}

end QL.P02
