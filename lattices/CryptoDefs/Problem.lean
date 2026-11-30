/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
public import CryptoDefs.Probability
public import Mathlib.Data.Fintype.Option

/-! Resources, problems, and the value of a program on an instance. Worst-case complexity (Complexity.lean) bounds
the value on every instance. -/

namespace Crypto

variable {Ω Ξ : Type}

/-! ## Resources. A memory access is one step however large the memory: read `time` with `space` and input length -/

/-- Bounds on a run; the program sees none of them, and by default it may take qubits. -/
public structure Resources : Type where
  /-- worst-case steps plus text and parameters; a gate is one step, far from its wall time -/
  time : ℕ
  /-- qubits in use at one time, an oracle's own workspace aside -/
  qubits : ℕ∞ := ⊤
  /-- words (text included) and qubits; input is free until overwritten; written output counts -/
  space : ℕ∞ := ⊤
  /-- calls, classical and coherent, of the names that are counted -/
  queries : ℕ∞ := ⊤
  /-- layers of one measurement-free episode; freed qubits restart, so not attained with `qubits` -/
  depth : ℕ∞ := ⊤

/-- The machine never holds more than `N` qubits. -/
@[expose] public def Prog.QubitsWithin [DecidableEq Ω] [DecidableEq Ξ] (ar : Arity Ω Ξ) (P : Prog Ω Ξ) (ps : List ℕ)
    (N : ℕ∞) : Prop :=
  ∀ (O : Oracle ar) (R : QOracle ar) (input : List Word) (fuel : ℕ),
    ∀ r ∈ exec ar O R fuel (Cfg.start P ps input []), r.1.bank.W ≤ N

/-! Branches of weight 0 count, and an oracle may answer one query differently each time: a host may answer so. -/

/-- Started with parameters `ps`, `P` keeps to `B` on every input, whatever the oracles answer. -/
public structure Prog.Uses [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] (P : Prog Ω Ξ) (ar : Arity Ω Ξ)
    (ps : List ℕ) (B : Resources) (counted : Ω → Bool := fun _ => true) : Prop where
  qubits : P.QubitsWithin ar ps B.qubits
  halts : ∀ (O : Oracle ar) (R : QOracle ar) (input : List Word), ∀ r ∈ P.run ar O R ps B.time input 0,
    r.halted ∧ r.cost ≤ B.time ∧ r.space ≤ B.space ∧ r.depth ≤ B.depth ∧
      (∑ o with counted (o.elim id ar.emb), r.calls o : ℕ) ≤ B.queries

/-! ## Adjoining an oracle: a further classical name `none`, which sees only its own exchanges -/

/-- One oracle's query width, answer width and price. -/
public structure OracleSpec : Type where
  (inLen outLen price : ℕ)

/-- The exchanges (query, answer) with one oracle, latest first. -/
public abbrev OracleSpec.Log (r : OracleSpec) : Type := List (BitVec r.inLen × BitVec r.outLen)

/-- The names `Ω` (under `some`) and one more (`none`). -/
public abbrev Adjoin (Ω : Type) : Type := Option Ω

/-- The names of `ar`, and one more as `r` says. -/
public abbrev Arity.adjoin (ar : Arity Ω Ξ) (r : OracleSpec) : Arity (Adjoin Ω) Ξ where
  inLen | none => r.inLen | some o => ar.inLen o
  outLen | none => r.outLen | some o => ar.outLen o
  price | none => r.price | some o => ar.price o
  emb o := some (ar.emb o)
  qprice := ar.qprice
  qdepth := ar.qdepth

variable {ar : Arity Ω Ξ} {r : OracleSpec}

/-- The exchanges with the adjoined oracle. -/
@[expose] public def Transcript.log (t : Transcript (ar.adjoin r)) : r.Log :=
  t.filterMap fun | ⟨none, q, a⟩ => some (q, a) | _ => none

/-- The other exchanges. -/
@[expose] public def Transcript.base (t : Transcript (ar.adjoin r)) : Transcript ar :=
  t.filterMap fun | ⟨some o, q, a⟩ => some ⟨o, q, a⟩ | _ => none

/-- `O` with the further oracle `f`; neither sees the exchanges of the other. -/
@[expose] public def Oracle.adjoin (O : Oracle ar) (f : r.Log → BitVec r.inLen → BitVec r.outLen) :
    Oracle (ar.adjoin r)
  | none, t, q => f t.log q
  | some o, t, q => O o t.base q

/-- The next of `T` values drawn in advance, after the exchanges `t`; none once they are spent. -/
@[expose] public def freshAt {α β : Type} {T : ℕ} (xs : Fin T → α) (t : List β) : Option α :=
  if h : t.length < T then some (xs ⟨_, h⟩) else none

/-- A solver's names: those of `ar`, and a coin, which returns a random word at price 1. -/
public abbrev Arity.withCoin (ar : Arity Ω Ξ) : Arity (Adjoin Ω) Ξ := ar.adjoin ⟨0, wordBits, 1⟩

/-! ## Problems -/

/-- A problem of one size, with oracles `Ω`; those named by `Ξ` may be asked coherently. -/
public structure Problem (Ω Ξ : Type) : Type 1 where
  ar : Arity Ω Ξ
  Inst : Type
  input : Inst → List Word
  /-- a coherent call is answered as a first classical call would be, and is not recorded -/
  oracle : Inst → Oracle ar
  outLen : ℕ
  /-- the payoff of an output after the given exchanges -/
  score : Inst → Transcript ar → BitVec outLen → ℝ

/-- The score of a search problem: 1 for a win, else 0. -/
@[expose] public noncomputable def winScore (win : Prop) [Decidable win] : ℝ := if win then 1 else 0

namespace Problem

variable [DecidableEq Ω] [DecidableEq Ξ] (A : Problem Ω Ξ) (P : Prog (Adjoin Ω) Ξ) (ps : List ℕ) (T : ℕ)

/-- The mean score of `P` on `x` in time `T`, over its coins and measurements. -/
@[expose] public noncomputable def value (x : A.Inst) : ℝ :=
  Ex (uniform (Fin T → Word)) fun c => Prog.haltedPayoff (fun r => A.score x r.side.base r.out)
    (P.run A.ar.withCoin ((A.oracle x).adjoin fun t _ => (freshAt c t).getD 0) (fun o => A.oracle x (A.ar.emb o) [])
      ps T (A.input x) A.outLen)

open Classical in
/-- The probability that the output of `P` on `x` scores 1. -/
@[expose] public noncomputable def successProb (x : A.Inst) : ℝ :=
  { A with score x t y := winScore (A.score x t y = 1) }.value P ps T x

/-- The advantage of `P`: the absolute mean value on a uniform instance (0 if there is none). -/
@[expose] public noncomputable def adv [Fintype A.Inst] : ℝ := |(∑ x, A.value P ps T x) / Fintype.card A.Inst|

end Problem

end Crypto
