/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
public import ConsistencyDefs.Strings
import CryptoConsistency.CircuitToMachine.Program
import CryptoConsistency.MachineToCircuit.Family
import CryptoConsistency.Models.Circuits
import CryptoConsistency.UniformFamilies
import Crypto.Words.PolyBd

/-! # Uniform families of circuits follow programs without oracles -/

namespace Crypto.Complexity

/-- The probabilities of the outputs of a circuit add up to 1. -/
public theorem QCirc.sum_outProb (C : QCirc) (x : List Bool) {m : ℕ} : ∑ y : BitVec m, C.outProb x y = 1 :=
  (Finset.sum_fiberwise ..).trans (C.nsq_final x)

/-- The circuits of a uniform family have polynomial size. -/
public theorem TM2.Uniform.size_le {C : ℕ → QCirc} (h : TM2.Uniform C) : ∃ c, ∀ n, (C n).size ≤ poly c n :=
  h.exists_size_le

variable {P : Prog Empty Empty}

variable (P) in
/-- One uniform family follows a program for any time. If `2 ^ k` bounds the time and the length of the input, circuit
number `2 ^ k + |x|` gives each result of `m` bits at least as often as the program halts with it in time. For the least
such `k` this number is linear in the bounds, so the circuit is printed in time polynomial in them. -/
public theorem circuits_simulate_machine (m : LenExpr) : ∃ C, TM2.Uniform C ∧ ∀ {k T} {x : List Bool},
    x.length < 2 ^ k → T ≤ 2 ^ k →
      ∀ y : BitVec (m.eval x.length), Machine.outProb P T x y ≤ (C (2 ^ k + x.length)).outProb x y := by
  obtain ⟨C, uniform, -, le⟩ := MachineToCircuit.exists_family P (.sub .var (.div (.nextPow2 .var) 2)) .var m
  refine ⟨C, uniform, fun {k T x} hx hT => le ?_ (le_add_right hT)⟩
  have : (2 ^ k + x.length).log2 = k := (Nat.log2_eq_iff (by omega)).2 (by omega)
  simp [LenExpr.eval, nextPow2, bitLen, this, pow_succ]

/-- The `m` result bits of a polynomial-time program have the law of the first `m` wires of a uniform family. -/
public theorem circuits_sample_machine {c : ℕ} (time : ∀ n, P.Uses .empty [n] { time := poly c n }) (m : LenExpr) :
    ∃ C, TM2.Uniform C ∧ ∀ (x : List Bool) (y : BitVec (m.eval x.length)),
      Machine.outProb P (poly c x.length) x y = (C x.length).outProb x y :=
  have ⟨C, uniform, _, le⟩ := MachineToCircuit.exists_family P .var (.poly c) m
  ⟨C, uniform, fun _ => outProb_eq_of_le (time _).time (QCirc.sum_outProb ..) (le rfl le_rfl)⟩

/-- Promise BQP on the machine is promise BQP: polynomial-time programs and uniform families tell the same pairs of
languages apart. -/
public theorem promiseBQP_iff (yes no : Language Bool) :
    (∃ (P : Prog Empty Empty) (c : ℕ), (∀ n, P.Uses .empty [n] { time := poly c n }) ∧ ∀ x,
      (x ∈ yes → 2 / 3 ≤ Machine.outProb P (poly c x.length) x 1#1) ∧
        (x ∈ no → Machine.outProb P (poly c x.length) x 1#1 ≤ 1 / 3)) ↔
    ∃ C, TM2.Uniform C ∧ ∀ x,
      (x ∈ yes → 2 / 3 ≤ (C x.length).prob x true) ∧ (x ∈ no → (C x.length).prob x true ≤ 1 / 3) := by
  constructor
  · rintro ⟨P, c, time, h⟩
    obtain ⟨C, uniform, same⟩ := circuits_sample_machine time (.const 1)
    exact ⟨C, uniform, fun x => (same x 1#1 ▸ h x :)⟩
  · rintro ⟨C, uniform, h⟩
    obtain ⟨P, c, time, same⟩ := uniform.exists_decider
    exact ⟨P, c, fun n => Prog.uses_time_iff.2 (time n), fun x => same x _ ▸ h x⟩

end Crypto.Complexity
