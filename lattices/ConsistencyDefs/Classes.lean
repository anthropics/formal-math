/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Problems

/-! # The complexity classes of the machine

One program, started with the length of the input, solves a family of problems; it may use the coin. -/

namespace Crypto.Complexity

/-- Programs without quantum instructions, or all programs; both have the coin. -/
public inductive Model : Type where
  | classical | quantum

/-- The programs of a model. -/
@[expose] public def Model.Admits {Ω Ξ : Type} : Model → Prog Ω Ξ → Prop
  | .classical, P => P.classical
  | .quantum, _ => True

/-! ## Solving a family of problems in polynomial time or space -/

section
variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] (k : Model) (p : ℕ → ℝ) (A : ℕ → Problem Ω Ξ)

/-- With probability `p n` the run halts in polynomial time with a solution; the other runs are free. -/
@[expose] public def WonBy : Prop :=
  ∃ (P : Prog (Adjoin Ω) Ξ) (c : ℕ), k.Admits P ∧ ∀ n x, p n ≤ (A n).successProb P [n] (poly c n) x

/-- With probability `p n` the run halts with a solution in some time `T`; over `T` transitions it takes polynomial
space, whatever the coin shows. -/
@[expose] public def WonInSpace : Prop :=
  ∃ (P : Prog (Adjoin Ω) Ξ) (c : ℕ), k.Admits P ∧ ∀ n x, ∃ T, p n ≤ (A n).successProb P [n] T x ∧
    ∀ coin, ∀ r ∈ P.run (A n).ar.withCoin (((A n).oracle x).adjoin coin) (fun o => (A n).oracle x ((A n).ar.emb o) [])
      [n] T ((A n).input x) 0, r.space ≤ poly c n

variable [Fintype Ω] [Fintype Ξ]

/-- Success with probability `p n`; every run halts in polynomial time, on every input, whatever the oracles answer. -/
@[expose] public def SolvedBy : Prop :=
  ∃ (P : Prog (Adjoin Ω) Ξ) (c : ℕ), k.Admits P ∧ P.Solves A (fun n => { time := poly c n }) p

/-- The same in polynomial space: every run halts in some time `T n`, which is free. -/
@[expose] public def SolvedInSpace : Prop :=
  ∃ (P : Prog (Adjoin Ω) Ξ) (c : ℕ) (T : ℕ → ℕ), k.Admits P ∧
    P.Solves A (fun n => { time := T n, space := poly c n }) p

end

/-! ## The classes

For `p ≤ 1 / 2` they hold every language: a coin decides it. -/

/-- No oracle, or an oracle for `L`. The resources are bounded whatever the oracle answers, or only when it answers for
`L`; in the second form runs that lose need not halt. The textbook class, whose runs all halt under true answers, lies
between the two forms; for `p = 1` it is the second. -/
public inductive Access : Type where
  | alone | onAllAnswers (L : Language Bool) | onTrueAnswers (L : Language Bool)

variable (k : Model) (p : ℝ)

/-- The languages decided in polynomial time with probability `p`. -/
@[expose] public def PolyTime : (access : Access := .alone) → Set (Language Bool)
  | .alone => {K | SolvedBy k (fun _ => p) (decision K)}
  | .onAllAnswers L => {K | ∃ d, SolvedBy k (fun _ => p) (decisionWith L d K)}
  | .onTrueAnswers L => {K | ∃ d, WonBy k (fun _ => p) (decisionWith L d K)}

/-- The languages decided in polynomial space with probability `p`. -/
@[expose] public def PolySpace : (access : Access := .alone) → Set (Language Bool)
  | .alone => {K | SolvedInSpace k (fun _ => p) (decision K)}
  | .onAllAnswers L => {K | ∃ d, SolvedInSpace k (fun _ => p) (decisionWith L d K)}
  | .onTrueAnswers L => {K | ∃ d, WonInSpace k (fun _ => p) (decisionWith L d K)}

namespace Machine

/-- P on the machine: classical programs that never err. -/
public abbrev P (access : Access := .alone) : Set (Language Bool) := PolyTime .classical 1 access

/-- BPP on the machine. -/
public abbrev BPP (access : Access := .alone) : Set (Language Bool) := PolyTime .classical (2 / 3) access

/-- BQP on the machine. -/
public abbrev BQP (access : Access := .alone) : Set (Language Bool) := PolyTime .quantum (2 / 3) access

/-- PSPACE on the machine: classical programs that never err. -/
public abbrev PSPACE (access : Access := .alone) : Set (Language Bool) := PolySpace .classical 1 access

end Machine

end Crypto.Complexity
