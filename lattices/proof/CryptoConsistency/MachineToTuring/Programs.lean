/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Machine
public import ConsistencyDefs.Strings
public import ConsistencyDefs.Turing
public import Crypto.Machine.Text
public import Crypto.Words.PolyBd
import Crypto.Machine.ClassicalRun
import CryptoConsistency.MachineToTuring.Stacks
import CryptoConsistency.Models.TuringRun
import CryptoConsistency.Simulation.Interpreter.Main
import CryptoConsistency.Strings.Outputs

/-! # A classical program without oracles on a Turing machine

The computation of the program is one path without events. Its stack machine follows this path and is a Turing
machine. -/

namespace Crypto.Complexity.MachineToTuring

open Stacks
open scoped PolyBd

variable {P : Prog Empty Empty} {f : List Bool → List Bool}

/-- The bounds at space `T`, for an output of `L ≤ T` bits. -/
public theorem bounds_of_le {C n T L : ℕ} (short : L ≤ T) :
    C * ((n + T + L + 1) * (n + T + L + 1) ^ 3) ≤ C * 16 * (n + T + 1) ^ 4 ∧
      C * (n + T + L + 1) ^ 2 ≤ C * 16 * (n + T + 1) ^ 2 :=
  have twice : n + T + L + 1 ≤ 2 * (n + T + 1) := by omega
  ⟨calc _ ≤ C * (2 * (n + T + 1) * (2 * (n + T + 1)) ^ 3) := by gcongr
      _ = _ := by ring,
    calc _ ≤ C * (4 * (n + T + 1)) ^ 2 := by gcongr; omega
      _ = _ := by ring⟩

/-- A Turing machine follows the stack machine that follows the program. -/
public theorem exists_turing (cl : P.Classical) : ∃ (A : Turing.TM2ComputableAux Bool Bool) (C : ℕ),
    ∀ {x y T} {S : ℕ}, Machine.Outputs P x y T S →
      TM2.Outputs A x y (C * ((x.length + T + y.length + 1) * (x.length + S + y.length + 1) ^ 3))
        (C * (x.length + S + y.length + 1) ^ 2) := by
  obtain ⟨M, C, follows⟩ := Interpreter.exists_stackMachine P
  obtain ⟨A, turing⟩ := exists_tm2 M
  refine ⟨A, C, fun out => ?_⟩
  obtain ⟨κ, tree, time⟩ := out.within.tree_eq_final cl rfl
  have path := tree ▸ ITree.Path.done _
  exact turing (follows path (le_of_add_le_right time)
    (le_of_add_le_right (Prog.spaceWithin_iff.1 out.spaceWithin _ rfl _ _ _ path)) (out.final cl))

/-- What a classical program puts out in polynomial time, a Turing machine prints in polynomial time. -/
public theorem exists_printing (cl : P.Classical) {T : ℕ → ℕ} (hT : PolyBd T) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (c : ℕ), ∀ x y, Machine.Outputs P x y (T x.length) →
      Nonempty (Turing.TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm) (some (y.map A.outputAlphabet.symm))
        (poly c x.length)) := by
  obtain ⟨A, C, follows⟩ := exists_turing cl
  obtain ⟨c, hc⟩ : ∃ c, ∀ n, C * 16 * (n + T n + 1) ^ 4 ≤ poly c n := PolyBd.le_poly (by poly_bd)
  exact ⟨A, c, fun x y out => ((follows out.inTime).mono ((bounds_of_le out.short).1.trans (hc _)) le_rfl).halts⟩

/-- Polynomial time on the word RAM is polynomial time on Turing machines. -/
public theorem polyTimeStr : Machine.PolyTimeStr f → TM2.PolyTimeStr f
  | ⟨_, c, cl, _, out⟩ =>
    have ⟨A, d, prints⟩ := exists_printing cl (.poly c)
    ⟨⟨A, Polynomial.X ^ d + Polynomial.C d, fun x => by simpa [poly] using Classical.choice (prints x _ (out x))⟩⟩

/-- Polynomial space on the word RAM is polynomial space on Turing machines. -/
public theorem polySpaceStr : Machine.PolySpaceStr f → TM2.PolySpaceStr f
  | ⟨_, c, cl, hP⟩ => by
    obtain ⟨A, C, follows⟩ := exists_turing cl
    obtain ⟨d, hd⟩ : ∃ d, ∀ n, C * (n + poly c n + poly c n + 1) ^ 2 ≤ poly d n := PolyBd.le_poly (by poly_bd)
    refine ⟨A, d, fun x => ?_⟩
    obtain ⟨short, T, out⟩ := hP x
    exact ⟨_, (follows out).mono le_rfl (le_trans (by gcongr) (hd _))⟩

end Crypto.Complexity.MachineToTuring
