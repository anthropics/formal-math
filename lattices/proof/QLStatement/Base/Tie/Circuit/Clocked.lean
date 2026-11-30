/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Banks
public import QLStatement.Base.Tie.Circuit.Swaps

/-! TRUSTED. A given quantum program is executed for a given number of steps. -/

public section

namespace QL

open Crypto Deferred

/-- An execution of a program that is told `ps` and given `input`, for `T` steps; `m` bits of the output are read. -/
structure RunQuery where
  ps : List ℕ
  input : List Word
  T : ℕ
  m : ℕ

instance : Enc RunQuery := ⟨fun q => enc (q.ps.map UnaryNumber.mk, q.input, UnaryNumber.mk q.T, UnaryNumber.mk q.m)⟩

/-- The answer is the output with the number of steps that were taken, or `none` if the program has not ended. -/
@[expose, reducible] def clockSig : Interface := ⟨RunQuery, fun q => Option (BitVec q.m × ℕ)⟩

/-- The bank after a gate, or after a measurement with its outcome; the cell `c` is the qubit `base + c`. -/
@[expose] noncomputable def Deferred.Operation.apply (base : ℕ) (K : QBank) : Operation × Bool → QBank
  | (.inl (U, cs), _) =>
    (qubits id K.W K.W U.1 (base + cs.getD · 0)).elim K fun q => ⟨K.W, .conj (onQubits U.2 q.1) K.qs⟩
  | (.inr c, b) => QAct.apply K (.read (base + c) b)

/-- On `W` qubits, of which those from the number `top` on are zero, the acts `l` do what `f` does. -/
@[expose] def QAct.Do (W top : ℕ) (l : List QAct) (f : QState W → QBank) : Prop :=
  ∀ σ : QState W, (∀ x y, σ x y ≠ 0 → ∀ i ≥ top, ¬x.getLsbD i ∧ ¬y.getLsbD i) → l.foldl QAct.apply ⟨W, σ⟩ = f σ

/-- The first measurement among the acts finds `b`, and the others find zero. -/
@[expose] def QAct.Find (l : List QAct) (b : Bool) : Prop :=
  ∀ i, (l.filterMap QAct.outcome).getD i false = (decide (i = 0) && b)

/-- On new qubits, of which the first `N` are the cells, the acts carry out the operations one after the other and find
their outcomes; the other new qubits are zero before and after each operation. Acts that change nothing may follow. Then
new qubits are measured and reset, and all are given back. -/
@[expose] def Deferred.CarriedOut (N : ℕ) (ops : List (Operation × Bool)) (acts : List QAct) : Prop :=
  ∃ (base n : ℕ) (parts : List (List QAct)) (idle last : List QAct), N ≤ n ∧
    List.Forall₂ (fun l o => QAct.Do (base + n) (base + N) l (Operation.apply base ⟨_, ·⟩ o) ∧ QAct.Find l o.2)
      parts ops ∧ QAct.Do (base + n) (base + N) idle (⟨_, ·⟩) ∧ QAct.Cleared base last ∧
    acts = .fresh base n :: parts.flatten ++ idle ++ last ++ [.free n]

namespace RunQuery

variable (q : RunQuery) (A : Prog Empty Empty)

/-- The answers are the outputs of the executions of at most `T` steps, each with the number of its steps. -/
@[expose] def IsLaw (μ : PMF (Option (BitVec q.m × ℕ))) : Prop :=
  ∀ y j, μ.toOuterMeasure {o | ∃ i ≤ j, o = some (y, i)} = .ofReal (outputWeight A q.ps (min j q.T) q.input (· = y))

/-- The branch with the operations `ops` ends within `j` steps, and it is cut off if fewer steps are allowed. -/
@[expose] def Takes (ops : List (Operation × Bool)) (past : ℕ → List Snapshot → Prop) (y : BitVec q.m) (j : ℕ) : Prop :=
  Timed A q.ps q.input j ops past (some y) ∧
    ∀ i < j, ∃ l past', l <+: ops ∧ Timed A q.ps q.input i l past' (none : Option (BitVec q.m))

/-- An execution of `A` that is stopped after `T` steps: the gates and measurements of a branch of `A` are carried out,
with the outcomes of this branch, on `3 T` cells for its qubits; the answer, with the steps of the branch, and all its
states are recorded. -/
@[expose] def seen : Behavior (Sight .empty) (Option (BitVec q.m × ℕ)) := .once fun y l =>
  ∃ (ops : List (Operation × Bool)) (past : _) (states : List Snapshot) (acts : List QAct) (m : ℕ) (s : BitVec m),
    Timed A q.ps q.input q.T ops past (y.map (·.1)) ∧ (∀ z ∈ y, q.Takes A ops past z.1 z.2) ∧
    past ops.length states ∧ CarriedOut (3 * q.T) ops acts ∧ Says s (y, states) ∧
    l.map (·.1) = acts.map .act ++ (toWords s).map .note

end RunQuery

end QL
