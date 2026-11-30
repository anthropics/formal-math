/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
public import Crypto.Spec.Solves
import CryptoConsistency.BoundedError.BQP
import CryptoConsistency.BoundedError.Vote
import CryptoConsistency.CircuitToMachine.Program
import CryptoConsistency.Coins.Draw
import CryptoConsistency.Coins.Tape
import CryptoConsistency.Languages.Inclusions

/-! # A clock: what is won in polynomial time is solved in polynomial time

For decision problems without oracle. The coin is replaced, by a tape or by qubits, and the program without oracles is
stopped in time, by a Turing machine or by a circuit. -/

namespace Crypto.Complexity

open Prog

variable {k : Model} {K : Language Bool} {p : ℕ → ℝ}

/-- A classical program: the coins are read from a tape, the program is stopped, and the tape is drawn. -/
theorem WonBy.clock_classical (h : WonBy .classical p (decision K)) : SolvedBy .classical p (decision K) :=
  have ⟨_, hL, _, h⟩ := h.exists_predicate
  .of_predicate hL h

/-- A program that does not use the coin, but may use qubits, does as well and always keeps to its time. -/
public theorem WonBy.clock_withCoin (h : WonBy k p (decision K)) : ∃ (Q : Prog Empty Empty) (d : ℕ),
    Q.withCoin.Solves (decision K) (fun n => { time := poly d n }) p :=
  have ⟨_, uniform, _, good⟩ := h.exists_family
  have ⟨Q, d, time, same⟩ := uniform.exists_decider
  ⟨Q, d, solves_withCoin_iff.2 ⟨time, fun x => (good x).trans_eq (same x _).symm⟩⟩

/-- A program of the same model does as well and always keeps to its time. -/
public theorem WonBy.clock (h : WonBy k p (decision K)) : SolvedBy k p (decision K) := by
  cases k
  exacts [h.clock_classical, have ⟨_, d, h⟩ := h.clock_withCoin; ⟨_, d, trivial, h⟩]

/-- Clock, vote, clock again: from any constant above one half to any constant below one. -/
public theorem WonBy.amplify {p q : ℝ} (h : WonBy k (fun _ => p) (decision K)) (hp : 1 / 2 < p) (hq : q < 1) :
    SolvedBy k (fun _ => q) (decision K) :=
  have ⟨e, small⟩ := Voting.exists_one_div_poly_le (sub_pos.2 hq)
  ((h.clock.vote_const hp e).mono fun n => by linarith [small n]).clock

end Crypto.Complexity
