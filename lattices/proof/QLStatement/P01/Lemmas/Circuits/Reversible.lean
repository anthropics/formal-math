/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.ProgramCode
public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Tie.Circuit.Gates

/-! TRUSTED. Paper 1, Fact A.10 (a): reversible computation. The deterministic algorithms are programs of the machine,
given by their descriptions; registers have one qubit for each bit. -/

public section

namespace QL

open Crypto Staged

/-- `d` describes a deterministic program that computes `f i` from `x i` in time `T`, with any memory. -/
@[expose] def Stab.Computes {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    (d : ProgramTable.Table × ℕ) (T : ℕ) (x : ∀ i, α i) (f : ∀ i, β i) : Prop :=
  ∃ P S, ProgramTable.DescribesAt d.1 nofun P d.2 ∧ ∀ i, DeterministicTime P (x i) T (space := S) (· = f i)

variable {n m : ℕ}

/-- The bit string in a register. -/
@[expose] def Bits.string (t : Bits n) : List Bool := .ofFn t.toBools

/-- Two registers, one after the other. -/
@[expose] def Bits.strings (p : Bits n × Bits m) : List Bool := p.1.string ++ p.2.string

namespace Common

open Bits

/-- `F(t)` is computed into the second register: `|t⟩|0⟩ ↦ |t⟩|F(t)⟩`. -/
@[expose] noncomputable def computeInto (F : Bits n → Bits m) : Staged (Bits n × Bits m) (Bits n × Bits m) :=
  tidy (writes (fun p => (p.1, p.2 + F p.1)) id)

/-- Proof of the second assertion: `F(t)` is computed into a second register; the inverse of the circuit that computes
`t` from `F(t)` is applied; the contents of the registers are exchanged. -/
@[expose] noncomputable def inPlace (F : Equiv.Perm (Bits n)) : Staged (Bits n × Bits n) (Bits n × Bits n) :=
  computeInto F ⨾ (through Prod.swap (computeInto F.symm)).adj ⨾ writes Prod.swap id

variable (𝒢 : GateSet) (W : Prog Empty Empty) (C : ℕ)

/-- Fact A.10 (a), the first assertion, for values of any fixed length `m`; P02, P03 (Reversible computation):
`|t⟩|y⟩ ↦ |t⟩|y ⊕ F(t)⟩`. `W` is given the algorithm, the length of `t` and `T`. -/
@[expose] def ReversibleCircuit : Prop :=
  ∀ (d : ProgramTable.Table × ℕ) (n m T : ℕ) (F : Bits n → Bits m), n ≤ T → leafCount d ≤ T →
    Stab.Computes d T string (fun t => string (F t)) →
    BuildsOn 𝒢 W (d, UnaryNumber.mk n, UnaryNumber.mk T) ((T + 2) ^ C) (fun _ : Unit => computeInto F)
      (fun _ => strings) (fun _ => strings) ∧
    ∀ t y p, (computeInto F).mat p (t, y) = if p = (t, y + F t) then 1 else 0

/-- Fact A.10 (a), the second assertion: `|t⟩|0⟩ ↦ |F(t)⟩|0⟩`, where `d'` describes the algorithm for `F⁻¹`. -/
@[expose] def InPlaceCircuit : Prop :=
  ∀ (d d' : ProgramTable.Table × ℕ) (n T : ℕ) (F : Equiv.Perm (Bits n)), n ≤ T → leafCount d ≤ T → leafCount d' ≤ T →
    Stab.Computes d T string (fun t => string (F t)) → Stab.Computes d' T string (fun t => string (F.symm t)) →
    BuildsOn 𝒢 W (d, d', UnaryNumber.mk n, UnaryNumber.mk T) ((T + 2) ^ C) (fun _ : Unit => inPlace F)
      (fun _ => strings) (fun _ => strings) ∧
    ∀ t p, (inPlace F).mat p (t, 0) = if p = (F t, 0) then 1 else 0

/-- Fact A.10 (a), the first assertion in the form that the proof of Lemma 13.1 uses: the circuit is a list `D` of NOT,
controlled-NOT and Toffoli gates, given by their controls and targets, on the registers for `t` and `F(t)` and on `A`
ancillas. -/
@[expose] def ReversibleGates : Prop :=
  ∀ (d : ProgramTable.Table × ℕ) (n m T : ℕ) (F : Bits n → Bits m), n ≤ T → leafCount d ≤ T →
    Stab.Computes d T string (fun t => string (F t)) →
    ∃ (A : ℕ) (D : List (List ((Fin n ⊕ Fin m) ⊕ Fin A) × ((Fin n ⊕ Fin m) ⊕ Fin A))),
      DeterministicTime W (d, UnaryNumber.mk n, UnaryNumber.mk T) ((T + 2) ^ C : ℕ) (· = D) ∧
        D.length + A ≤ (T + 2) ^ C ∧ (∀ g ∈ D, g.1.length ≤ 2 ∧ g.1.Nodup ∧ g.2 ∉ g.1 ∧ ∀ k, g.2 ≠ .inl (.inl k)) ∧
      let bits (t : Bits n) (y : Bits m) : (Fin n ⊕ Fin m) ⊕ Fin A → Bool :=
        Sum.elim (Sum.elim (t · = 1) (y · = 1)) fun _ => false
      ∀ t, D.foldl (fun v g => Function.update v g.2 (v g.2 ^^ g.1.all v)) (bits t 0) = bits t (F t)

end Common

end QL
