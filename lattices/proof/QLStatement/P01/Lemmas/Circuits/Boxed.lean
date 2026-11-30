/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.GateSets
public import QLStatement.P01.Lemmas.Circuits.Lift

/-! TRUSTED. Paper 1, Corollary 4.6 and Theorem 4.11: the applications of `Prep`, counted among the gates that are
written. `Prep` is one further gate `V`, any unitary operator that keeps the qubits of the input. A gate is written as
its index, so that the program is given the same for all `V` (`enc_boxed`). In the size `V` counts as one operation, and
`Q` bounds its qubits; `SourceBoxed.filled` and `LiftBoxed.filled` put the gates of `Prep` back. Here `k = κ - 1`. -/

public section

namespace QL

open Crypto Matrix

namespace GateSet

variable (𝒢 : GateSet) {l : ℕ} (V : unitaryGroup (BitVec l) ℂ)

/-- The gate `V` in the set `𝒢.adjoin V` (`PaperDetails/P01/GateSets`). -/
abbrev box : (𝒢.adjoin V).Gate := ⟨0, Nat.succ_pos _⟩

/-- Its inverse, which the statements forbid. -/
abbrev boxInv : (𝒢.adjoin V).Gate := ⟨1, Nat.le_add_left ..⟩

variable {𝒢 V} in
/-- `V` is replaced by the circuit `C`, and a gate of `𝒢` stays; the value at the inverse of `V` is not used. -/
@[expose] noncomputable def fill {n : ℕ} (C : List (Placed l 𝒢.Gate)) :
    Placed n (𝒢.adjoin V).Gate → List (Placed n 𝒢.Gate)
  | ⟨⟨0, _⟩, _, distinct⟩ => C.map (·.move distinct)
  | ⟨⟨1, _⟩, _, _⟩ => []
  | ⟨⟨g + 2, h⟩, qubit, distinct⟩ => [⟨⟨g, Nat.lt_of_add_lt_add_right h⟩, qubit, distinct⟩]

end GateSet

/-- The number of times that the circuit applies the gate with the index of `g`. -/
@[expose] noncomputable def Common.QuantumCircuit.uses {𝒢 : GateSet} (C : Common.QuantumCircuit 𝒢.Gate)
    (g : 𝒢.Gate) : ℕ :=
  C.gates.countP (·.gate.1 = g.1)

namespace Sieve

open F2 Staged Gamma IntLat

/-- The circuits `D` with the one gate `V` in the place of the gates of `Prep`. -/
@[expose, reducible] def Circuits.boxed {n : ℕ} {𝒢 : GateSet} (D : Circuits n 𝒢.Gate)
    (V : unitaryGroup (BitVec (D.a + D.m + 0)) ℂ) : Circuits n (𝒢.adjoin V).Gate :=
  ⟨D.a, D.m, D.w, [⟨𝒢.box V, id, fun _ _ => id⟩], D.actGates.map (GateSet.old V)⟩

variable (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- Corollary 4.6: `U_i` contains `w^(k-i)` applications of `Prep`; `n = k - i`. The circuit for the controlled action
is that of `SourceCircuit`. -/
@[expose] def SourceBoxed : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) 𝒢.Gate) V, LiftPar r k Q (D.boxed V) → ∀ i, 1 ≤ i → i ≤ k →
    let n := k - i
    let w := r * r + 1
    let p := ((UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D.boxed V), UnaryNumber.mk i)
    (∀ X : Set (LiftData r k (D.boxed V)), X.InjOn (·.input) →
      Common.ListsOnCells (𝒢.adjoin V) P p ((Q + 2) ^ C) ((n + 1) ^ 2 * w ^ n * (Q + 2) ^ C)
        (fun x : X => x.1.circuit n) (fun _ _ => []) fun _ => Tree.cells r (Fin D.m → Bool) n) ∧
    ∀ x : LiftData r k (D.boxed V), (∀ U : Common.QuantumCircuit (𝒢.adjoin V).Gate, U.IsUniform P p ((Q + 2) ^ C) →
        U.uses (𝒢.box V) = w ^ n ∧ U.uses (𝒢.boxInv V) = 0) ∧
      ∀ Δ ε₁, (D.boxed V).Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ → x.PreparesHiding i (w ^ n * ε₁)

/-- Theorem 4.11: the circuit contains at most `N` applications of `Prep`. -/
@[expose] def LiftBoxed [Elimination] : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) 𝒢.Gate) V, LiftPar r k Q (D.boxed V) →
    let N := copies r (k + 1)
    (∀ X : Set (LiftData r k (D.boxed V)), X.InjOn (·.input) →
      Uniform (𝒢.adjoin V) P C r Q (UnaryNumber.mk k, D.boxed V) (N * (Q + 2) ^ C)
        fun x : X => x.1.trial.map fun L l => (L l).mat) ∧
    ∀ x : LiftData r k (D.boxed V), (∀ 𝒞 : Common.QuantumCircuit (𝒢.adjoin V).Gate,
        𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D.boxed V) ((Q + 2) ^ C) →
          𝒞.uses (𝒢.box V) ≤ N ∧ 𝒞.uses (𝒢.boxInv V) = 0) ∧
      ∃ μ, x.trial.HasLaw μ ∧ ∀ Δ ε₁, (D.boxed V).Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ →
        1 - 1 / 16 - N * ε₁ ≤ μ.prob {L | ↑(Subgroup.closure (Set.range L)) = signs x.G k}

end Sieve

end QL
