/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Lift

/-! TRUSTED. Paper 1, Corollary 4.6 and Theorem 4.11 with the sizes of Definition A.8: `Q` bounds numbers of gates, and
the given circuits may have any number of qubits; `k = κ - 1`. -/

public section

namespace QL.Sieve

open Crypto Matrix Ket Common Gamma

namespace Circuits

variable {n : ℕ} {𝔤 : Type} [Gates 𝔤]

/-- The circuits `D` consist of the gates of `D₀`, on further qubits. -/
structure Inside (D₀ D : Circuits n 𝔤) : Type where
  input : Fin D₀.a ↪ Fin D.a
  register : Fin D₀.m ↪ Fin D.m
  ancillas : Fin D₀.w ↪ Fin D.w
  prep : D.prepGates = D₀.prepGates.map (·.move (sideBySide (sideBySide input register) (.refl (Fin 0))).injective)
  act : D.actGates =
    D₀.actGates.map (·.move (sideBySide (sideBySide (sideBySide input (.refl (Fin n))) register) ancillas).injective)

/-- The circuits as printed in Corollary 4.6 and Theorem 32.16: `Prep` acts on `M` qubits, among them the `m` qubits of
the register on which the group acts; the others are its ancillas. -/
structure Printed (n : ℕ) (𝔤 : Type) [Gates 𝔤] : Type where
  (a m M w : ℕ)
  register : Fin m ↪ Fin M
  prepGates : List (Placed (a + M + 0) 𝔤)
  actGates : List (Placed (a + n + m + w) 𝔤)

/-- The circuit for the controlled action, on the register on which the group acts. -/
@[expose, reducible] def Printed.acting (D : Printed n 𝔤) : Circuits n 𝔤 := ⟨D.a, D.m, D.w, [], D.actGates⟩

/-- `Prep`, and the gates of the action on the register of all qubits of `Prep`. -/
@[expose, reducible] def Printed.padded (D : Printed n 𝔤) : Circuits n 𝔤 :=
  ⟨D.a, D.M, D.w, D.prepGates, D.actGates.map
    (·.move (sideBySide (sideBySide (sideBySide (.refl _) (.refl _)) D.register) (.refl _)).injective)⟩

end Circuits

section
variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤] {r k : ℕ}

/-- A circuit for products in `Γ`: it reads `x` and `y`, in whatever form, and writes `x * y` into its output
register. As the form of the input is open, a circuit that copies a product given in its input meets this: as a
hypothesis it asks no more than a circuit that writes `r² k` qubits, so the statements assume less than the print. -/
@[expose] def Multiplies (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (C : QuantumCircuit 𝔤) : Prop :=
  r * r * k ≤ C.outputQubits ∧ ∃ input : Gamma G k × Gamma G k → List Bool, ∀ p,
    circuitOperator C.gates *ᵥ ket (C.join (input p) [] 0) = ket (C.join (input p) (.ofFn (p.1 * p.2).bits) 0)

/-- The hypothesis of Corollary 4.6 on `Q`. The bound for echelon forms is not needed. -/
structure GatesLe (r k Q : ℕ) (D : Circuits (r * r * k) 𝔤) : Prop where
  rank : 1 ≤ r
  level : 1 ≤ k
  wf : D.WF
  prep : D.prepGates.length ≤ Q
  act : D.actGates.length ≤ Q
  products : ∃ (G : Matrix (Fin r) (Fin r) ℤ) (C : QuantumCircuit 𝔤), Multiplies G k C ∧ C.gates.length ≤ Q

/-- The situation `x'` has the lattice and the gates of `x`: only qubits on which no gate acts are left out or added. -/
structure LiftData.Trims {D D' : Circuits (r * r * k) 𝔤} (x' : LiftData r k D') (x : LiftData r k D) : Prop where
  form : x'.G = x.G
  gates : ∃ (D₀ : Circuits (r * r * k) 𝔤) (h : D₀.Inside D) (h' : D₀.Inside D'), x'.x ∘ h'.input = x.x ∘ h.input

end

variable (𝒢 : GateSet) (C : ℕ)

/-- Corollary 4.6; `n = k - i`. -/
@[expose] def SourceByGates : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) 𝒢.Gate), GatesLe r k Q D → ∀ i, 1 ≤ i → i ≤ k → ∀ x : LiftData r k D,
    ∃ (D' : _) (x' : LiftData r k D'), x'.Trims x ∧
      let n := k - i
      let w := r * r + 1
      let X : Set (LiftData r k D') := {x'}
      ∃ (U A : QuantumCircuit 𝒢.Gate) (b b' : ℕ), let cells b y := inCells b (Tree.cells r (Fin D'.m → Bool) n y)
        U.size ≤ (n + 1) ^ 2 * w ^ n * (Q + 2) ^ C ∧
        U.AppliesOn bitsOf (fun x : X => x.1.circuit n) (fun _ _ => []) (fun _ => cells b) ∧
        Placed.Contain 𝒢.Gate (fun x : X => x.1.circuit n) 0 (· = w ^ n) ∧
        A.size ≤ (n + 1) * w ^ n * (Q + 2) ^ C ∧
        A.AppliesOn bitsOf (fun x : Σ x : X, Gamma x.1.G k => treeAction x.1.1.action n x.2) (fun _ => cells b')
          (fun _ => cells b') ∧
        ∀ Δ ε₁, D.Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ → x'.PreparesHiding i (w ^ n * ε₁)

/-- Theorem 4.11, for each input: the circuit may depend on it. The uniform form is `LiftCircuit`. -/
@[expose] def LiftByGates [Elimination] : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) 𝒢.Gate), GatesLe r k Q D → ∀ x : LiftData r k D,
    ∃ (D' : _) (x' : LiftData r k D'), x'.Trims x ∧
      let N := copies r (k + 1)
      let X : Set (LiftData r k D') := {x'}
      (∃ 𝒞 : QuantumCircuit 𝒢.Gate, 𝒞.size ≤ N * (Q + 2) ^ C ∧
        𝒞.CarriesOut bitsOf (fun x : X => x.1.trial.map fun L l => (L l).mat) fun _ => bitsOf) ∧
      Placed.Contain 𝒢.Gate (fun x : X => x.1.trial.circuit) 0 (· ≤ N) ∧
      ∃ μ, x'.trial.HasLaw μ ∧ ∀ Δ ε₁, D.Source x.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ →
        1 - 1 / 16 - N * ε₁ ≤ μ.prob {L | ↑(Subgroup.closure (Set.range L)) = signs x'.G k}

end QL.Sieve
