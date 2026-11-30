/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Unitary
public import QLStatement.Base.Model.Trim
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Tie.Given.TwoCopies

/-! TRUSTED. Paper 3, proof of Lemma 18.8: the variant of Fact 2.2 for two subroutines. -/

public section

namespace QL

open Common Matrix Staged Crypto

variable {G : Type} [Gates G]

/-! ## Programs with two subroutines

In the templates that a program generates, a call on a register with an even number applies the first circuit, one on a
register with an odd number the second. In a run, the first bit names the circuit and the others are its input. -/

namespace Common

/-- The step is a call of the second circuit. -/
@[expose] def Template.Step.second {w r : ℕ} : Template.Step w r G → Bool
  | .call _ _ _ k => decide (k.1 % 2 = 1)
  | _ => false

variable [Gates.Matrices G] (C D : QuantumCircuit G)

/-- As `Template.prob` without advice, with copies of `C` and `D`. -/
@[expose] noncomputable def Template.probTwo (T : Template G) (y : BitVec T.qubits) : ℝ :=
  ∑ h : Fin T.registerCount → BitVec (C.otherQubits + D.otherQubits),
    ‖T.steps.foldl (fun ψ s => s.matrix (C.beside D s.second) *ᵥ ψ)
    (Pi.single (0, fun _ => 0) 1) (y, h)‖ ^ 2

/-- As `QuantumCircuit.spec`. -/
@[expose] def QuantumCircuit.specTwo : OracleClass (Template G) fun _ => List Bool := fun T =>
  {μ | T.WellFormed (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits) →
    ∀ y : BitVec T.qubits, μ (some (List.ofFn fun i : Fin T.qubits => y[i])) = .ofReal (T.probTwo C D y)}

end Common

namespace P03

section
variable [Gates.Matrices G] (C D : QuantumCircuit G)

/-- The oracle that runs templates with copies of `C` and `D`, and `C` or `D` on a given input. -/
@[expose] def servingTwo : OracleClass (Request G) fun _ => List Bool
  | .template T => C.specTwo D T
  | .run x => let V := C.beside D (x.headD false)
    {(V.law (x.tail.getD · false)).map fun y => some (.ofFn y)}

/-- As `Calling`: at most `Q` calls in all, which are runs of `C` or `D` or coherent calls of `C`, `D` and their
inverses. -/
structure CallingTwo {α γ : Type} [Enc α] [Enc γ] [Enc G] (P : PolyOracleProgram) (u : ℕ) (x : α) (Q T : ℕ)
    (Φ : PMF (Option γ) → Prop) : Prop where
  formed : P.Asks u x (servingTwo C D) (∀ S ∈ ·, S.WF (C.inputQubits + D.inputQubits) (C.outputQubits + D.outputQubits))
  calls : P.Spends u x (servingTwo C D) (·.directions.length) Q
  size : P.Spends u x (servingTwo C D) Request.size T
  output : P.Outputs u x (Obeys · (servingTwo C D)) Φ

end

/-! ## It behaves as the program -/

section
variable [Gates.Matrices G] {a o w r : ℕ} (𝓡 : Universal.Given a o)

/-- The first or the second circuit of `𝓡`, as one step. -/
@[expose, reducible] noncomputable def either (k : Bool) : Socket a o :=
  ⟨𝓡.W, 𝓡.zero, fun x => named 0 (step (Universal.dir 𝓡 k false x))⟩

/-- As the stages of `Template.trial`. -/
@[expose] noncomputable def stagesTwo :
    List (Template.Step w r G) → Staged ((Fin w → Bool) × (Fin r → 𝓡.W)) ((Fin w → Bool) × (Fin r → 𝓡.W))
  | [] => map id
  | s :: l => s.staged (either 𝓡 s.second) ⨾ (holdsBits (·.1) ⨾ cleanBut (·.1) (·.2)) ⨾ stagesTwo l

/-- As `Request.trial`. -/
@[expose] noncomputable def Request.trialTwo : Request G → Trial (List Bool)
  | .template T => .born (map (fun _ => (fun _ => false, fun _ => 𝓡.zero)) ⨾ stagesTwo 𝓡 T.steps) fun p => .ofFn p.1
  | .run x => (((either 𝓡 (x.headD false)).run (x.tail.getD · false)).trial 𝓡.zero).map .ofFn

variable (C D : QuantumCircuit G)

/-- As `Imitates`: with copies of `C` and `D` the steps `S` are the unitary implementation, with `m` output qubits, of
an algorithm that makes requests, all copies acting on one register, and on the inputs with `ok` this algorithm behaves
as `P`. -/
@[expose]
def ImitatesTwo [Enc G] (S : Marked G) (P : PolyOracleProgram) (κ u m : ℕ) (ok : ∀ {α : Type} [Enc α], α → Prop) :
    Prop :=
  ∃ (t : (Fin (64 * κ) → Bool) → Alg (runSig G) (Fin (P.width κ u) → Bool)) (𝓢 : Socket (64 * κ) m),
    let text (z : BinaryTree) : Alg (runSig G) (Option BinaryTree) :=
      (t fun k => (bitsOf z).getD k false).bind fun y => .pure (reading (.ofFn y))
    Universal.OnFixed (S.steps.map (·.1)) ∧ S.Carries C D 𝓢 ∧
    Universal.Implements (fun z : {z : BinaryTree // (bitsOf z).length ≤ 64 * κ} => bitsOf z.1) (fun _ => reading)
      (fun z 𝓡 s => s = ⟨runSig G, text z.1, Sum.rec Trial.coins (Request.trialTwo 𝓡)⟩)
      ⟨(C.beside D false).socket, some (C.beside D true).socket.circuit⟩ 𝓢 ∧
    ∀ (α : Type) [Enc α] (x : α), (bitsOf x).length ≤ 64 * κ → ok x →
      Generates (servingTwo C D) P κ u x (t fun k => (bitsOf x).getD k false)

end

/-- Nothing is assumed; holds for every standard set of gates. Proof of Lemma 18.8, step «A variant of Fact 2.2», last
sentence, for a program `P` that makes at most `Q ≤ T` calls in all of two subroutines `U₁` and `U₂`; the registers are
as in `Jointly`. The circuit `D` is `S`, which does not depend on `U₁` and `U₂`, written out with `2 Q` copies for each
subroutine (the qubits on which no gate acts are omitted); the sum of the numbers of gates replaces `|𝒱'|`, and the sum
of the sizes replaces `b''` in the time. -/
@[expose] def TogetherTwo (𝒢 : GateSet) (P : PolyOracleProgram) (M : Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ S : (Fin 8 → ℕ) → Marked 𝒢.Gate, ∀ κ u T Q a₁ o₁ a₂ o₂ (U₁ U₂ : QuantumCircuit 𝒢.Gate),
    U₁.WellFormed → U₂.WellFormed → a₁ + o₁ + (a₂ + o₂) ≤ T → Q ≤ T →
      let n := ![κ, u, T, Q, a₁, o₁, a₂, o₂]
      let V₁ := U₁.resize a₁ o₁; let V₂ := U₂.resize a₂ o₂
      let N : ℕ := (κ + u + T + 2) ^ C * (U₁.size + U₂.size + 1) * ((U₁.size + U₂.size).log2 + 2) ^ C
      (S n).WF (a₁ + a₂) (o₁ + o₂) ∧ (∀ k, (S n).calls k = 2 * Q) ∧
      DeterministicTime M (fun k => unary (n k), U₁, U₂) N fun D : QuantumCircuit 𝒢.Gate =>
        D.WellFormed ∧ D.Unitary ∧ D.inputQubits = 64 * κ ∧
          D.size ≤ (κ + u + T + 2) ^ C * (1 + (U₁.gates.length + U₂.gates.length)) ∧
        (S n).Copied V₁.trim V₂.trim D ∧
        (ImitatesTwo V₁ V₂ (S n) P κ u D.outputQubits fun x =>
          ∃ (γ : Type) (_ : Enc γ) (μ : PMF (Option γ)), CallingTwo V₁ V₂ P u x Q T (· = μ)) ∧
        ∀ (α γ : Type) [Enc α] [Enc γ] (x : α), (bitsOf x).length ≤ 64 * κ → ∀ μ : PMF (Option γ),
          CallingTwo V₁ V₂ P u x Q T (· = μ) →
            ∀ y, spells (D.law fun k => (bitsOf x).getD k false) y = μ (some y)

end P03

end QL
