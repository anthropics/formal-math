/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.P01.Text.Ideals.Runs

/-! TRUSTED. Paper 1: the number of qubits of the Las Vegas algorithms of Parts 1 and 4. By Definition A.8 it is the
largest number of qubits of the circuits that the algorithm executes, no qubit being used again. Here it is bounded for
the texts, whose calls are answered by the circuits that are written over any set of gates; for the programs on the
machine it is `CircuitQubits`. The parameter `β` of a circuit is the bit length of the call; `C` and `C'` are the
constants of `SamplesCircuit` and `AmplifyCircuit`. Nothing is assumed. -/

public section

namespace QL.IntLat

open Crypto Matrix Sieve Sampler

variable (C C' CT : ℕ)

/-- The call meets the hypotheses of Proposition 7.3, and the bound of `SamplesCircuit` is at most `Q`. -/
@[expose] def DrawWithin (Q : ℝ) (q : Draw) : Prop :=
  1 ≤ q.m ∧ IsDraw q ∧ parN (q.m + 1) (145 * q.m ^ 2) * (leafCount q + 2) ^ C ≤ Q

/-- The call meets the hypotheses of Corollary 5.3, and the bound of `AmplifyCircuit` is at most `Q`. -/
@[expose] def UnitsWithin (Q : ℝ) (q : UnitsQuery) : Prop :=
  1 ≤ q.r ∧ Matrix.PosDef q.G ∧ 2 ≤ q.R ∧ IsShortDual q.G q.W q.R ∧ 0 < q.ε ∧ q.ε < 1 ∧
    parN q.r q.R * (leafCount q + 2) ^ C' ≤ Q

/-- A bound that every content of the measured register of the circuit of Proposition 7.3 meets. -/
abbrev measurable : AllowedAnswers drawSig := fun q => q.Fits (leafCount q)

/-- Theorem 1.1, for `G` given in `β = 64 κ` bits, as in `ThmRotations`. -/
@[expose] def RotationQubits : Prop :=
  ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, (∃ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B ∧ G = Bᵀ * B) →
    ∀ κ input, Gives κ input G → let T := TT CT m (64 * κ)
      (frame G).Asks (measurable.add ⊤) (Sum.elim (DrawWithin C T) (UnitsWithin C' T))

/-- Theorem 1.4 (a), and Corollary 1.5 (a), for `G` given in `β = 64 κ` bits, as in `ThmShortDual`. -/
@[expose] def DualQubits : Prop :=
  ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G → ∀ κ input, Gives κ input G →
    (prepare G).Asks measurable (DrawWithin C (TT CT m (64 * κ)))

end QL.IntLat

namespace QL.NumberFields

open Crypto NumberField Module

/-- And the proof of Theorem 26.3: `t` executes the algorithm of Proposition 7.5 and the circuit of Proposition 7.3 on
lattices of rank at most `n`. -/
@[expose] def OnRanks (n : ℕ) {α : Type} (t : Alg Part1 α) : Prop :=
  t.Asks (fun x => (Part1.texts false x).Out ⊤) (fun x => ∀ q, x = .inl q → q.1 ≤ n) ∧
    (t.subst (Part1.texts false)).Asks IntLat.measurable (·.m ≤ n)

/-- Given the field `F` and `rest` in `β` bits, the algorithm `t` works on lattices of rank at most `n` and has at most
`T(n, β)` qubits. -/
@[expose] def FieldInp.FewQubits (F : FieldInp) (c CT : ℕ) {ρ α : Type} [Enc ρ] (rest : ρ) (t : Alg Part1 α) : Prop :=
  OnRanks F.n t ∧ ∀ κ input, Gives κ input (F.x, rest) →
    (t.subst (Part1.texts false)).Asks IntLat.measurable (IntLat.DrawWithin c (IntLat.TT CT F.n (64 * κ)))

variable [Presents] [∀ d, (Roots.task d).Method] (𝒦 : Fields)

/-- Theorem 26.3, Proposition 30.5, Proposition 30.6 (a): the number of qubits in the sense of Definition A.8, where no
qubit is used again, and the ranks of the lattices; `c` is the constant of `IntLat.SamplesCircuit`. -/
structure IdealQubits (C₂ c CT : ℕ) : Prop where
  forms : ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (𝔪 : FractionalIdealOf F.K),
    IsIdealBasis 𝔪 (F.rows B) → F.FewQubits c CT B (integralForm C₂ 𝔪)
  vectors : ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (I : FractionalIdealOf F.K),
    IsIdealBasis I (F.rows B) → F.FewQubits c CT B (shortVectors C₂ (F.rows B))
  subfields : ∀ F : FieldInp, 𝒦 F.K → ∀ (E : IntermediateField ℚ F.K) (A B : Matrix (Fin (finrank ℚ E)) (Fin F.n) ℚ)
    (I : FractionalIdealOf E), IsIdealBasisIn I (F.rows B) → F.FewQubits c CT (A, B) (shortVectors C₂ (F.rows B))
  aux : ∀ F : FieldInp, 𝒦 F.K → ∀ (B : Matrix (Fin F.n) (Fin F.n) ℚ) (ε : ℚ) (I : FractionalIdealOf F.K),
    IsIdealBasis I (F.rows B) → F.FewQubits c CT (B, ε) (idealAux C₂ (F.rows B) ε)

end QL.NumberFields
